(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(** Twin of Lean/Urge/AppendOnly.lean: the append-only discipline of history: an admitted transition moves the head
    to a strictly later commit id, a silent rewrite is a move to an earlier or the same one, and a recovery that
    strictly extends its prior snapshot is no silent rewrite. Over the history records of Coq/UrgeAdmitKleisli.v; zero
    Axiom, Parameter or open proof obligations. *)

From Stdlib Require Import List Lia.
Require Import UMSTFormal.UrgeAdmitKleisli.

Definition appendOnlyCommitMove (t : HistoryTransition) : Prop := (commitId (htPrior t) < commitId (htPost t))%nat.
Definition appendOnlyInvariant (t : HistoryTransition) : Prop := appendOnlyCommitMove t.
Definition silentRewrite (t : HistoryTransition) : Prop := (commitId (htPost t) <= commitId (htPrior t))%nat.
Definition appendOnlyAdmittedTransition (t : HistoryTransition) : Prop :=
  admissibleHistoryTransition t /\ appendOnlyInvariant t.
Definition appendOnlyHistoryChain (ts : list HistoryTransition) : Prop := forall t, In t ts -> appendOnlyCommitMove t.
Definition recoveryAppendOnly (prior post : HistorySnapshot) : Prop := (commitId prior < commitId post)%nat.
Definition silentRewriteSnapshots (prior post : HistorySnapshot) : Prop := (commitId post <= commitId prior)%nat.

Theorem recoveryAppendOnly_refusesSilentRewrite (prior post : HistorySnapshot) (h : recoveryAppendOnly prior post) :
  ~ silentRewriteSnapshots prior post.
Proof. unfold recoveryAppendOnly, silentRewriteSnapshots in *. lia. Qed.

Definition selfHealAppendOnly (t : HistoryTransition) : Prop := recoveryAppendOnly (htPrior t) (htPost t).
