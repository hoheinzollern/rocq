(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(* $Id$ *)

open Constr
open Environ
open Vmvalues

val val_of_constr : env -> Genlambda.evars -> constr -> Vmvalues.values

(** Serializes VM evaluation regions across domains; see the implementation
    for the locking discipline. *)
val with_vm_lock : (unit -> 'a) -> 'a

val vm_interp : tcode -> values -> vm_env -> int -> values
