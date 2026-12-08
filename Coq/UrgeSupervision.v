(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ===================================================================== *)
(*  UMST-Formal: UrgeSupervision.v                                        *)
(*                                                                        *)
(*  Twin of Lean/Urge/Supervision.lean: 5-phase supervision loop          *)
(*  (observe -> reconcile -> selfHeal -> verify -> record) and local vs   *)
(*  offline transport admissibility. Zero Axiom, Parameter or Admitted.   *)
(* ===================================================================== *)

From Stdlib Require Import List Bool.
Import ListNotations.

Inductive TransportChannel : Type :=
  | chLocal | chGit | chMesh | chRemote | chOffline.

Definition canCarry (ch : TransportChannel) : bool :=
  match ch with
  | chOffline => false
  | _ => true
  end.

Inductive SupervisionPhase : Type :=
  | observe | reconcile | selfHeal | verify | record.

Inductive SupervisionTier : Type :=
  | fast | slow.

Definition budgetUs (t : SupervisionTier) : nat :=
  match t with
  | fast => 100000
  | slow => 1000000
  end.

Definition phaseOrder : list SupervisionPhase :=
  [observe; reconcile; selfHeal; verify; record].

Theorem phaseOrder_len : length phaseOrder = 5.
Proof. reflexivity. Qed.

Definition localCycleAdmissible (ch : TransportChannel) : bool :=
  canCarry ch.

Theorem local_admissible : localCycleAdmissible chLocal = true.
Proof. reflexivity. Qed.

Theorem offline_inadmissible : localCycleAdmissible chOffline = false.
Proof. reflexivity. Qed.
