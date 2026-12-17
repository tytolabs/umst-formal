(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(** Twin of Lean/Urge/ExcitementImport.lean: Urge history recovery is the selection of Coq/Excitement.v, with no
    second argmin; recovery and its bare form agree with select, an empty successor list gives the residue
    noCandidates, and a recovered successor is an admissible step from the prior head. Zero Axiom, Parameter or
    open proof obligations. *)

From Stdlib Require Import QArith List.
Import ListNotations.
Require Import UMSTFormal.Concrete.Gate UMSTFormal.Excitement.

Section Recovery.

Variable jointFreeEnergy : ThermodynamicState -> Q.

(** The context of a history recovery: the prior head and its admissible successor candidates. *)
Record HistoryRecoveryCtx : Type := mkHistoryRecoveryCtx {
  prior : ThermodynamicState;
  successors : list (Cand prior)
}.

Definition urgeRecovery (ctx : HistoryRecoveryCtx) : Cand (prior ctx) + Residue :=
  select jointFreeEnergy (prior ctx) (successors ctx).

Definition urgeRecoverySelect (p : ThermodynamicState) (succs : list (Cand p)) : Cand p + Residue :=
  select jointFreeEnergy p succs.

Theorem urgeRecovery_eq_select (ctx : HistoryRecoveryCtx) :
  urgeRecovery ctx = select jointFreeEnergy (prior ctx) (successors ctx).
Proof. reflexivity. Qed.

Theorem urgeRecoverySelect_eq_select (p : ThermodynamicState) (succs : list (Cand p)) :
  urgeRecoverySelect p succs = select jointFreeEnergy p succs.
Proof. reflexivity. Qed.

Theorem urgeRecovery_eq_urgeRecoverySelect (ctx : HistoryRecoveryCtx) :
  urgeRecovery ctx = urgeRecoverySelect (prior ctx) (successors ctx).
Proof. reflexivity. Qed.

Theorem urgeRecovery_empty (p : ThermodynamicState) : urgeRecoverySelect p [] = inr noCandidates.
Proof. reflexivity. Qed.

Theorem urgeRecovery_admissible (p : ThermodynamicState) (succs : list (Cand p)) (c : Cand p)
  (h : urgeRecoverySelect p succs = inl c) : admissible p (tgt p c).
Proof. exact (step p c). Qed.

End Recovery.

Definition excitementImportProductionWired : bool := false.
