(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(************************************************************************)
(** {6 Tables of opaque proof terms} *)

(** We now store opaque proof terms apart from the rest of the environment.
    This way, we can quickly load a first half of a .vo file without these opaque
    terms, and access them only when a specific command (e.g. Print or
    Print Assumptions) needs it. *)

type 'a const_entry_body = 'a Entries.proof_output Future.computation

type opaque_result =
| OpaqueCertif of Safe_typing.opaque_certificate Future.computation
| OpaqueValue of Opaqueproof.opaque_proofterm

(** Current table of opaque terms *)

module Summary =
struct
  type t = opaque_result Opaqueproof.HandleMap.t
  let state : t ref = ref Opaqueproof.HandleMap.empty
  let init () = state := Opaqueproof.HandleMap.empty
  let freeze () = !state
  let unfreeze s = state := s

  let drain_hook : (unit -> unit) ref = ref (fun () -> ())

  let join ?(except=Future.UUIDSet.empty) () =
    let () = !drain_hook () in
    let iter i pf = match pf with
    | OpaqueValue _ -> ()
    | OpaqueCertif cert ->
      if Future.UUIDSet.mem (Future.uuid cert) except then ()
      else if Safe_typing.is_filled_opaque i (Global.safe_env ()) then
        assert (Future.is_over cert)
      else
        (* Little belly dance to preserve the fix_exn wrapper around filling *)
        Future.force @@ Future.chain cert (fun cert -> Global.fill_opaque cert)
    in
    Opaqueproof.HandleMap.iter iter !state

end

type opaque_disk = Opaqueproof.opaque_proofterm option array

let get_opaque_disk i t =
  let i = Opaqueproof.repr_handle i in
  let () = assert (0 <= i && i < Array.length t) in
  t.(i)

let set_opaque_disk i (c, priv) t =
  let i = Opaqueproof.repr_handle i in
  let () = assert (0 <= i && i < Array.length t) in
  let () = assert (Option.is_empty t.(i)) in
  let _, c = Constr.hcons c in
  t.(i) <- Some (c, priv)

let current_opaques = Summary.state

(* Domain-parallel Qed certification (ROCQ_PAR_QED=n): completed opaque proofs
   are queued and certified concurrently on OCaml domains at join time.
   [Safe_typing.check_opaque] does not modify the environment; certificates are
   then filled sequentially. The domain-unsafe hashconsing tables are switched
   to domain-local mode around the drain. *)
let par_qed =
  match Sys.getenv_opt "ROCQ_PAR_QED" with
  | Some s -> (try max 1 (int_of_string s) with Failure _ -> 1)
  | None -> 1

(* Under rocqbatch, the parent exports its live child count (rewritten on every
   spawn/reap); read it at drain time and only claim the slots the file-level
   scheduler cannot fill — our own slot plus any idle ones. Static ROCQ_PAR_QED
   remains the ceiling and the fallback outside rocqbatch. *)
let effective_par () =
  match Sys.getenv_opt "ROCQBATCH_WIDTH_FILE", Sys.getenv_opt "ROCQBATCH_JOBS" with
  | Some wf, Some js ->
    (try
       let ic = open_in wf in
       let width = int_of_string (String.trim (input_line ic)) in
       let () = close_in ic in
       let jobs = int_of_string js in
       max 1 (min par_qed (jobs - width + 1))
     with Sys_error _ | End_of_file | Failure _ -> par_qed)
  | _ -> par_qed

type pending_task = {
  pq_handle : Opaqueproof.opaque_handle;
  pq_output : Safe_typing.private_constants Entries.proof_output;
  pq_feedback : Stateid.t option;
}

let pending_qed : pending_task list ref = ref []

let finish_task i cert fid =
  let () = Global.fill_opaque cert in
  let () = Option.iter (fun id -> Feedback.feedback ~id Feedback.Complete) fid in
  current_opaques :=
    Opaqueproof.HandleMap.add i (OpaqueCertif (Future.from_val cert)) !current_opaques

let drain_pending () =
  let tasks = !pending_qed in
  let () = pending_qed := [] in
  match tasks with
  | [] -> ()
  | tasks ->
    let env = Global.safe_env () in
    let arr = Array.of_list tasks in
    let out = Array.make (Array.length arr) None in
    let run k =
      let t = arr.(k) in
      out.(k) <- Some (Safe_typing.check_opaque env t.pq_handle (t.pq_output))
    in
    let par = effective_par () in
    let () =
      if par <= 1 || Array.length arr = 1 then Array.iteri (fun k _ -> run k) arr
      else begin
        let () = Hashcons.set_dls_mode true in
        let finally () = Hashcons.set_dls_mode false in
        Fun.protect ~finally (fun () ->
            let next = Atomic.make 0 in
            let worker () =
              let exns = ref [] in
              let rec loop () =
                let k = Atomic.fetch_and_add next 1 in
                if k < Array.length arr then begin
                  (try run k with e -> exns := e :: !exns);
                  loop ()
                end
              in
              let () = loop () in
              !exns
            in
            let doms = List.init (min (par - 1) (Array.length arr - 1))
                (fun _ -> Domain.spawn (fun () ->
                     (* free the domain's C-level VM stack on the way out *)
                     Fun.protect ~finally:Vmvalues.release_vm_stack worker)) in
            let mine = worker () in
            let others = List.concat_map Domain.join doms in
            match List.append mine others with
            | [] -> ()
            | e :: _ -> raise e)
      end
    in
    Array.iteri (fun k t ->
        match out.(k) with
        | None -> CErrors.anomaly Pp.(str "unchecked parallel Qed task")
        | Some cert -> finish_task t.pq_handle cert t.pq_feedback)
      arr

let () = Summary.drain_hook := drain_pending

(* Mid-file readers of the opaque table force a pending handle inline. *)
let force_pending i =
  match List.partition (fun t -> Opaqueproof.repr_handle t.pq_handle = Opaqueproof.repr_handle i) !pending_qed with
  | [], _ -> ()
  | [t], rest ->
    let () = pending_qed := rest in
    let cert = Safe_typing.check_opaque (Global.safe_env ()) t.pq_handle t.pq_output in
    finish_task t.pq_handle cert t.pq_feedback
  | _ -> CErrors.anomaly Pp.(str "duplicate pending Qed task")

let declare_defined_opaque ?feedback_id i (body : Safe_typing.private_constants const_entry_body) =
  (* Note that the environment in which the variable is checked it the one when
     the thunk is evaluated, not the one where this function is called. It does
     not matter because the former must be an extension of the latter or
     otherwise the call to Safe_typing would throw an anomaly. *)
  match (if par_qed > 1 then Future.peek_val body else None) with
  | Some output ->
    let () = assert (not @@ Opaqueproof.HandleMap.mem i !current_opaques) in
    pending_qed := { pq_handle = i; pq_output = output; pq_feedback = feedback_id } :: !pending_qed
  | None ->
  let proof = Future.chain body begin fun (body, eff) ->
      let cert = Safe_typing.check_opaque (Global.safe_env ()) i (body, eff) in
      let () = Option.iter (fun id -> Feedback.feedback ~id Feedback.Complete) feedback_id in
      cert
    end
  in
  (* If the proof is already computed we fill it eagerly *)
  let () = match Future.peek_val proof with
  | None -> ()
  | Some cert -> Global.fill_opaque cert
  in
  let proof = OpaqueCertif proof in
  let () = assert (not @@ Opaqueproof.HandleMap.mem i !current_opaques) in
  current_opaques := Opaqueproof.HandleMap.add i proof !current_opaques

let declare_private_opaque opaque =
  let (i, pf) = Safe_typing.repr_exported_opaque opaque in
  (* Joining was already done at private declaration time *)
  let proof = OpaqueValue pf in
  let () = assert (not @@ Opaqueproof.HandleMap.mem i !current_opaques) in
  current_opaques := Opaqueproof.HandleMap.add i proof !current_opaques

let get_current_opaque i =
  let () = if par_qed > 1 then force_pending i in
  try
    let pf = Opaqueproof.HandleMap.find i !current_opaques in
    match pf with
    | OpaqueValue pf -> Some pf
    | OpaqueCertif cert ->
      let c, ctx = Safe_typing.repr_certificate (Future.force cert) in
      let ctx = match ctx with
      | Opaqueproof.PrivateMonomorphic _ -> Opaqueproof.PrivateMonomorphic ()
      | Opaqueproof.PrivatePolymorphic _ as ctx -> ctx
      in
      Some (c, ctx)
  with Not_found -> None

let get_current_constraints i =
  let () = if par_qed > 1 then force_pending i in
  try
    let pf = Opaqueproof.HandleMap.find i !current_opaques in
    match pf with
    | OpaqueValue _ -> None
    | OpaqueCertif cert ->
      let _, ctx = Safe_typing.repr_certificate (Future.force cert) in
      let ctx = match ctx with
      | Opaqueproof.PrivateMonomorphic ctx -> ctx
      | Opaqueproof.PrivatePolymorphic _ -> Univ.ContextSet.empty
      in
      Some ctx
  with Not_found -> None

let dump ?(except=Future.UUIDSet.empty) () =
  let n =
    if Opaqueproof.HandleMap.is_empty !current_opaques then 0
    else (Opaqueproof.repr_handle @@ fst @@ Opaqueproof.HandleMap.max_binding !current_opaques) + 1
  in
  let opaque_table = Array.make n None in
  let fold h cu f2t_map = match cu with
  | OpaqueValue p ->
    let i = Opaqueproof.repr_handle h in
    let () = opaque_table.(i) <- Some p in
    f2t_map
  | OpaqueCertif cert ->
    let i = Opaqueproof.repr_handle h in
    let f2t_map, proof =
      let uid = Future.uuid cert in
      let f2t_map = Future.UUIDMap.add uid h f2t_map in
      let c = Future.peek_val cert in
      let () = if Option.is_empty c && (not @@ Future.UUIDSet.mem uid except) then
          CErrors.anomaly
            Pp.(str"Proof object "++int i++str" is not checked nor to be checked")
      in
      f2t_map, c
    in
    let c = match proof with
    | None -> None
    | Some cert ->
      let (c, priv) = Safe_typing.repr_certificate cert in
      let priv = match priv with
      | Opaqueproof.PrivateMonomorphic _ -> Opaqueproof.PrivateMonomorphic ()
      | Opaqueproof.PrivatePolymorphic _ as p -> p
      in
      Some (c, priv)
    in
    let () = opaque_table.(i) <- c in
    f2t_map
  in
  let f2t_map = Opaqueproof.HandleMap.fold fold !current_opaques Future.UUIDMap.empty in
  (opaque_table, f2t_map)
