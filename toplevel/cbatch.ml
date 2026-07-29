(************************************************************************)
(* Batch compiler experiment: share the Require prefix across files.    *)
(* A parent process replays the common Require prefix once (as document *)
(* injections under a placeholder library), then forks one child per    *)
(* target file. Each child re-targets the still-empty current library   *)
(* to the file's dirpath (Declaremods.restart_library) and compiles     *)
(* normally; its own Require sentences hit the loaded-library cache.    *)
(************************************************************************)

type bopts = {
  files : string list;
  preload : string list;
  jobs : int;
  deps_file : string option;
}

let batch_usage = Boot.Usage.{
  executable_name = "rocqbatch";
  extra_args = "";
  extra_options = "\n\
rocqbatch specific options:\
\n  -batch-file f.v          add a file to compile (repeatable)\
\n  -batch-preload lib       Require lib in the shared prefix (repeatable; comma-separated ok)\
\n  -batch-j n               max concurrent children (default 4)\
\n"
}

let parse_batch extras =
  let rec go acc rest = function
    | [] -> acc, List.rev rest
    | "-batch-file" :: f :: tl -> go { acc with files = acc.files @ [f] } rest tl
    | "-batch-wave" :: tl -> go { acc with files = acc.files @ ["--"] } rest tl
    | "-batch-deps" :: f :: tl -> go { acc with deps_file = Some f } rest tl
    | "-batch-preload" :: l :: tl ->
      let libs = String.split_on_char ',' l in
      go { acc with preload = acc.preload @ libs } rest tl
    | "-batch-j" :: n :: tl -> go { acc with jobs = int_of_string n } rest tl
    | x :: tl -> go acc (x :: rest) tl
  in
  go { files = []; preload = []; jobs = 4; deps_file = None } [] extras

let batch_init _ injections ~opts:_ =
  Flags.quiet := true;
  System.trust_file_cache := true;
  injections

let compile_child ~check ~state f =
  let open Vernac.State in
  (* Defer major GC: marking mutates object headers, so a child's major
     collection would copy-on-write the entire inherited preload heap. *)
  let () = Gc.set { (Gc.get ()) with Gc.space_overhead = 800 } in
  let long_in, long_out =
    Common_compile.ensure_exists_with_prefix ~src:f ~tgt:None ~src_ext:".v" ~tgt_ext:".vo" in
  let ldir = Coqinit.dirpath_of_top (Coqargs.TopPhysical long_out) in
  let () = Declaremods.restart_library ldir in
  let () = Stm.refresh_initial_state ~doc:state.doc in
  (* Elpi-generated proofs (HB factories) may arrive as genuinely delayed
     futures in children; allow them and settle everything at join below. *)
  let () = Safe_typing.allow_delayed_constants := true in
  (* Sibling children write .vo files after the parent scanned the loadpath;
     the directory cache must not be trusted. *)
  let () = System.trust_file_cache := false in
  let () = Dumpglob.push_output Dumpglob.NoGlob in
  let source = Loc.InFile { dirpath = Some (Names.DirPath.to_string ldir); file = long_in } in
  let state = Vernac.load_vernac ~echo:false ~check ~state ~source long_in in
  let fullstate = Stm.finish ~doc:state.doc in
  let () = Common_compile.ensure_no_pending_proofs ~filename:long_in fullstate in
  let () = Stm.join ~doc:state.doc in
  let () = Opaques.Summary.join () in
  Library.save_library_to ~output_native_objects:false Library.ProofsTodoNone ldir long_out

let batch_run (bopts, stm_opts) ~opts injections =
  let open Vernac.State in
  let injections = injections @ List.map (fun spec ->
      let prefix, lib = match String.index_opt spec ':' with
        | Some i -> Some (String.sub spec 0 i),
                    String.sub spec (i+1) (String.length spec - i - 1)
        | None -> None, spec
      in
      Coqargs.RequireInjection { lib; prefix; export = None; allow_failure = false })
      bopts.preload
  in
  let placeholder = Filename.temp_file "rocqbatch" ".vo" in
  let doc, sid = Topfmt.(in_phase ~phase:LoadingPrelude)
      Stm.new_doc Stm.{ doc_type = VoDoc placeholder; injections } in
  let state = { doc; sid; proof = None; time = None } in
  let state = Load.load_init_vernaculars opts ~state in
  let check = Stm.AsyncOpts.(stm_opts.async_proofs_mode = APoff) in
  let () = flush_all () in
  let spawn f =
    match Unix.fork () with
    | 0 ->
      let code =
        try compile_child ~check ~state f; 0
        with e -> flush_all (); Topfmt.print_err_exn e; flush_all (); 1
      in
      exit code
    | pid -> pid
  in
  (* DAG scheduling: spawn any file whose in-tree dependencies (from the
     -batch-deps file, lines "tgt.v: dep1.v dep2.v ...") have completed —
     matching make's scheduling so cores stay saturated on chain-heavy trees.
     Children Require prior files fresh from disk; the external prefix stays
     shared from the parent. "--" wave markers are accepted and ignored. *)
  let deps : (string, string list) Hashtbl.t = Hashtbl.create 97 in
  let () = match bopts.deps_file with
    | None -> ()
    | Some df ->
      let ic = open_in df in
      (try
         while true do
           let line = input_line ic in
           match String.index_opt line ':' with
           | None -> ()
           | Some i ->
             let tgt = String.trim (String.sub line 0 i) in
             let ds = String.split_on_char ' '
                 (String.sub line (i+1) (String.length line - i - 1)) in
             Hashtbl.replace deps tgt (List.filter (fun s -> s <> "") ds)
         done
       with End_of_file -> close_in ic)
  in
  let files = List.filter (fun f -> f <> "--") bopts.files in
  let completed : (string, unit) Hashtbl.t = Hashtbl.create 97 in
  let pending = ref files in
  let running = ref [] in
  let failed = ref [] in
  (* Adaptive nested parallelism: children read the current scheduler width at
     Qed-drain time (see Opaques) and only spawn domains for slots the file
     level cannot fill. *)
  let width_file = Filename.temp_file "rocqbatch_width" ".txt" in
  let () = Unix.putenv "ROCQBATCH_WIDTH_FILE" width_file in
  let () = Unix.putenv "ROCQBATCH_JOBS" (string_of_int bopts.jobs) in
  let write_width () =
    try
      let oc = open_out width_file in
      let () = output_string oc (string_of_int (List.length !running)) in
      close_out oc
    with Sys_error _ -> ()
  in
  let is_ready f =
    match Hashtbl.find_opt deps f with
    | None -> true
    | Some ds -> List.for_all (fun d -> Hashtbl.mem completed d) ds
  in
  let rec fill () =
    if List.length !running < bopts.jobs && !failed = [] then
      match List.find_opt is_ready !pending with
      | Some f ->
        pending := List.filter (fun g -> g <> f) !pending;
        let pid = spawn f in
        running := (pid, f) :: !running;
        write_width ();
        fill ()
      | None -> ()
  in
  let () = fill () in
  let () =
    while !running <> [] do
      let pid, status = Unix.wait () in
      match List.assoc_opt pid !running with
      | None -> ()
      | Some f ->
        running := List.remove_assoc pid !running;
        write_width ();
        (match status with
         | Unix.WEXITED 0 ->
           Hashtbl.replace completed f ();
           Printf.eprintf "rocqbatch: done %s\n%!" f
         | _ ->
           failed := f :: !failed;
           (* Reap the remaining children so no orphan writes a partial .vo
              into a later build. *)
           List.iter (fun (p, _) -> try Unix.kill p Sys.sigterm with Unix.Unix_error _ -> ())
             !running);
        fill ()
    done
  in
  let () = try Sys.remove placeholder with Sys_error _ -> () in
  if !failed <> [] then begin
    Printf.eprintf "rocqbatch: FAILED: %s\n%!" (String.concat " " !failed);
    exit 1
  end else exit 0

let custom_batch : (bopts * Stm.AsyncOpts.stm_opt, 'b) Coqtop.custom_toplevel = Coqtop.{
  parse_extra = (fun opts extras ->
    let bopts, extras = parse_batch extras in
    let stm_opts, extras = Stmargs.parse_args opts extras in
    (bopts, stm_opts), extras);
  usage = batch_usage;
  init_extra = batch_init;
  run = batch_run;
  initial_args = Coqargs.default;
}

let main args =
  Coqtop.start_coq custom_batch args
