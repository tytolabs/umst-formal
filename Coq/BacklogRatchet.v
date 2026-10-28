(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ===================================================================== *)
(*  UMST-Formal: BacklogRatchet.v                                         *)
(*                                                                        *)
(*  Twin of Lean/BacklogRatchet.lean: the backlog ratchet of worklist     *)
(*  apply in the passive-route form. The open-cell count is the           *)
(*  potential; a step files f cells, removes r open cells and follows c   *)
(*  closes, conserves cells (o' + r + c = o + f) and is admitted when     *)
(*  f <= r + c. (1) An admitted step never raises the open count. (2)     *)
(*  Over a chain of admitted steps the final count is at most the         *)
(*  starting one, and the drop equals the summed dissipation. (3) Two     *)
(*  admitted steps compose to one admitted step whose counts are sums.    *)
(*  Zero Axiom, zero Admitted.                                            *)
(* ===================================================================== *)

From Stdlib Require Import Arith Lia.

Definition Admits (f r c : nat) : Prop := f <= r + c.

Definition Conserves (o o' f r c : nat) : Prop := o' + r + c = o + f.

Theorem step_nonincreasing : forall o o' f r c,
  Admits f r c -> Conserves o o' f r c -> o' <= o.
Proof. unfold Admits, Conserves. intros. lia. Qed.

Inductive Chain : nat -> nat -> nat -> Prop :=
  | chain_refl : forall o, Chain o o 0
  | chain_step : forall o o1 o2 d f r c,
      Admits f r c -> Conserves o o1 f r c -> Chain o1 o2 d ->
      Chain o o2 (d + (r + c - f)).

Theorem chain_dissipation : forall o o' d, Chain o o' d -> o' + d = o.
Proof.
  intros o o' d H. induction H as [o | o o1 o2 d f r c Ha Hc _ IH].
  - lia.
  - unfold Admits, Conserves in *. lia.
Qed.

Theorem chain_nonincreasing : forall o o' d, Chain o o' d -> o' <= o.
Proof. intros o o' d H. pose proof (chain_dissipation o o' d H). lia. Qed.

Theorem admits_compose : forall f1 r1 c1 f2 r2 c2,
  Admits f1 r1 c1 -> Admits f2 r2 c2 -> Admits (f1 + f2) (r1 + r2) (c1 + c2).
Proof. unfold Admits. intros. lia. Qed.

Theorem conservation_compose : forall o0 o1 o2 f1 r1 c1 f2 r2 c2,
  Conserves o0 o1 f1 r1 c1 -> Conserves o1 o2 f2 r2 c2 ->
  Conserves o0 o2 (f1 + f2) (r1 + r2) (c1 + c2).
Proof. unfold Conserves. intros. lia. Qed.
