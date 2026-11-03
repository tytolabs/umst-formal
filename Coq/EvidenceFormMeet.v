(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ===================================================================== *)
(*  UMST-Formal: EvidenceFormMeet.v                                       *)
(*                                                                        *)
(*  Twin of Lean/EvidenceFormMeet.lean: the meet of the charter's seven   *)
(*  evidence forms; Bounded below Derived and above Cited and Measured.   *)
(*  Zero Axiom, Parameter or Admitted.                                    *)
(* ===================================================================== *)

From Stdlib Require Import PeanoNat Nat.

Inductive EvidenceForm : Type :=
  | derived | bounded | measured | cited | policy | definition | absent.

Definition rank (f : EvidenceForm) : nat :=
  match f with
  | absent => 0
  | definition => 1
  | policy => 2
  | cited => 3
  | measured => 4
  | bounded => 5
  | derived => 6
  end.

Definition meet (a b : EvidenceForm) : EvidenceForm :=
  if Nat.leb (rank a) (rank b) then a else b.

Theorem meet_idempotent (f : EvidenceForm) : meet f f = f.
Proof. destruct f; reflexivity. Qed.

Theorem meet_commutative (a b : EvidenceForm) : meet a b = meet b a.
Proof. destruct a; destruct b; reflexivity. Qed.

Theorem meet_associative (a b c : EvidenceForm) :
  meet (meet a b) c = meet a (meet b c).
Proof. destruct a; destruct b; destruct c; reflexivity. Qed.

(** Bounded sits below Derived and above Cited and Measured. *)
Theorem bounded_below_derived : rank bounded < rank derived.
Proof. simpl. repeat constructor. Qed.

Theorem bounded_above_cited : rank cited < rank bounded.
Proof. simpl. repeat constructor. Qed.

Theorem bounded_above_measured : rank measured < rank bounded.
Proof. simpl. repeat constructor. Qed.
