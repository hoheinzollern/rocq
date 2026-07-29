(* Allocation-site profiler, enabled with ROCQCHK_MEMPROF=1 (parallel experiment). *)
let memprof_table : (string, int ref) Hashtbl.t = Hashtbl.create 997

let memprof_record bt words =
  let s = Printexc.raw_backtrace_to_string bt in
  let lines = String.split_on_char (Char.chr 10) s in
  let rec take k = function [] -> [] | x :: xs -> if k = 0 then [] else x :: take (k-1) xs in
  let key = String.concat (String.make 1 (Char.chr 10)) (take 4 lines) in
  match Hashtbl.find_opt memprof_table key with
  | Some r -> r := !r + words
  | None -> Hashtbl.add memprof_table key (ref words)

let () =
  if Sys.getenv_opt "ROCQCHK_MEMPROF" <> None then begin
    let open Gc.Memprof in
    let tracker = { null_tracker with
      alloc_minor = (fun a -> memprof_record a.callstack (a.n_samples * a.size); None);
      alloc_major = (fun a -> memprof_record a.callstack (a.n_samples * a.size); None) } in
    ignore (start ~sampling_rate:2e-6 ~callstack_size:14 tracker);
    at_exit (fun () ->
      let entries = Hashtbl.fold (fun k r acc -> (k, !r) :: acc) memprof_table [] in
      let entries = List.sort (fun (_,a) (_,b) -> compare b a) entries in
      let total = List.fold_left (fun s (_,n) -> s + n) 0 entries in
      Printf.eprintf "MEMPROF total sampled words %d; top sites:
" total;
      List.iteri (fun i (k,n) ->
          if i < 22 then
            Printf.eprintf "---- %.1f%%%% (%d)
%s
" (100.0 *. float n /. float total) n k)
        entries)
  end

let () = Coqchk_main.main ()
