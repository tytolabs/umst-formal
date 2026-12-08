(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(**
  UMST-Formal: Coq/UrgeNoWorkLost.v

  Rocq/Coq twin of [Lean/Urge/NoWorkLost.lean].
  Meso acting Urge — BP II §1 [NO-WORK-LOST] prime invariant:
  every admitted change remains reachable from at least one replica
  after any reachability-preserving operation; orphaning is refused.
*)

From Stdlib Require Import Bool Arith List.
Import ListNotations.

Module UMST_Urge_NoWorkLost.

(* ================================================================ *)
(* SECTION 1: Admitted change + replica reachability carriers       *)
(* ================================================================ *)

Record AdmittedChange : Type := mkAdmittedChange {
  ac_changeId  : nat;
  ac_contentId : nat;
  ac_commitId  : nat
}.

Record ReplicaReachability : Type := mkReplicaReachability {
  rr_replicaId    : nat;
  rr_reachableIds : list nat
}.

Definition reachableFromSomeReplica (c : AdmittedChange)
    (replicas : list ReplicaReachability) : Prop :=
  exists r, In r replicas /\ In (ac_changeId c) (rr_reachableIds r).

Inductive UrgeOperationKind : Type :=
  | OpSync
  | OpReconcile
  | OpTransport
  | OpRefuseHold.

Record UrgeOperation : Type := mkUrgeOperation {
  uo_kind                  : UrgeOperationKind;
  uo_preservesReachability : bool
}.

Definition applyOperation (replicas : list ReplicaReachability) (op : UrgeOperation)
    : list ReplicaReachability :=
  if uo_preservesReachability op then replicas
  else map (fun r => mkReplicaReachability (rr_replicaId r) []) replicas.

Definition orphansAdmittedChange (c : AdmittedChange)
    (post : list ReplicaReachability) : Prop :=
  ~ reachableFromSomeReplica c post.

Definition noWorkLost (c : AdmittedChange)
    (pre post : list ReplicaReachability) (_op : UrgeOperation) : Prop :=
  reachableFromSomeReplica c pre -> reachableFromSomeReplica c post.

Definition noWorkLostInvariant (c : AdmittedChange)
    (replicas : list ReplicaReachability) (op : UrgeOperation) : Prop :=
  noWorkLost c replicas (applyOperation replicas op) op.

(* ================================================================ *)
(* SECTION 2: Positive refuse + preserving-op theorems              *)
(* ================================================================ *)

Record OrphanRefusal : Type := mkOrphanRefusal {
  or_changeId : nat
}.

Definition refuseOrphan (changeId : nat) : OrphanRefusal :=
  mkOrphanRefusal changeId.

Theorem refuseOrphan_positive :
  forall (changeId : nat), or_changeId (refuseOrphan changeId) = changeId.
Proof.
  intro changeId. reflexivity.
Qed.

Theorem preservingOp_identity :
  forall (replicas : list ReplicaReachability) (op : UrgeOperation),
    uo_preservesReachability op = true ->
    applyOperation replicas op = replicas.
Proof.
  intros replicas op H.
  unfold applyOperation.
  rewrite H.
  reflexivity.
Qed.

Theorem noWorkLost_preservingOp :
  forall (c : AdmittedChange) (replicas : list ReplicaReachability) (op : UrgeOperation),
    uo_preservesReachability op = true ->
    reachableFromSomeReplica c replicas ->
    reachableFromSomeReplica c (applyOperation replicas op).
Proof.
  intros c replicas op H Hr.
  rewrite (preservingOp_identity replicas op H).
  exact Hr.
Qed.

Theorem noWorkLostInvariant_preservingOp :
  forall (c : AdmittedChange) (replicas : list ReplicaReachability) (op : UrgeOperation),
    uo_preservesReachability op = true ->
    noWorkLostInvariant c replicas op.
Proof.
  intros c replicas op H Hr.
  exact (noWorkLost_preservingOp c replicas op H Hr).
Qed.

Lemma reachableFromSomeReplica_dec :
  forall (c : AdmittedChange) (replicas : list ReplicaReachability),
    { reachableFromSomeReplica c replicas } + { ~ reachableFromSomeReplica c replicas }.
Proof.
  intros c replicas.
  induction replicas as [| r rs IH].
  - right. intros [r [Hin _]]. inversion Hin.
  - destruct (in_dec Nat.eq_dec (ac_changeId c) (rr_reachableIds r)) as [Hin | Hnin].
    + left. exists r. split; [left; reflexivity | exact Hin].
    + destruct IH as [Hrec | Hnone].
      * left. destruct Hrec as [r' [Hin' Hmem']].
        exists r'. split; [right; exact Hin' | exact Hmem'].
      * right. intros [r' [Hin' Hmem']].
        destruct Hin' as [Heq | Hin''].
        -- subst r'. exact (Hnin Hmem').
        -- apply Hnone. exists r'. split; assumption.
Qed.

Theorem noWorkLost_iff_not_orphan :
  forall (c : AdmittedChange) (pre post : list ReplicaReachability) (op : UrgeOperation),
    noWorkLost c pre post op <->
      (reachableFromSomeReplica c pre -> ~ orphansAdmittedChange c post).
Proof.
  intros c pre post op.
  unfold noWorkLost, orphansAdmittedChange.
  split.
  - intros H Hpre Hnot. exact (Hnot (H Hpre)).
  - intros H Hpre.
    destruct (reachableFromSomeReplica_dec c post) as [Hpost | Hnpost].
    + exact Hpost.
    + exfalso. exact (H Hpre Hnpost).
Qed.

(* ================================================================ *)
(* SECTION 3: Fixtures + catalog witnesses                          *)
(* ================================================================ *)

Definition fixtureChange : AdmittedChange :=
  mkAdmittedChange 101 5381 7.

Definition fixtureReplicaA : ReplicaReachability :=
  mkReplicaReachability 1 [101; 102].

Definition fixtureReplicaB : ReplicaReachability :=
  mkReplicaReachability 2 [202].

Definition fixtureCatalog : list ReplicaReachability :=
  [fixtureReplicaA; fixtureReplicaB].

Definition fixturePreservingOp : UrgeOperation :=
  mkUrgeOperation OpSync true.

Definition fixtureOrphaningOp : UrgeOperation :=
  mkUrgeOperation OpReconcile false.

Theorem fixture_reachable :
  reachableFromSomeReplica fixtureChange fixtureCatalog.
Proof.
  exists fixtureReplicaA.
  split.
  - left. reflexivity.
  - left. reflexivity.
Qed.

Theorem fixture_noWorkLost_preserving :
  noWorkLostInvariant fixtureChange fixtureCatalog fixturePreservingOp.
Proof.
  exact (noWorkLostInvariant_preservingOp fixtureChange fixtureCatalog fixturePreservingOp eq_refl).
Qed.

Theorem fixture_orphaning_clears_catalog :
  applyOperation fixtureCatalog fixtureOrphaningOp =
    [mkReplicaReachability 1 []; mkReplicaReachability 2 []].
Proof.
  reflexivity.
Qed.

Theorem fixture_orphan_after_bad_op :
  orphansAdmittedChange fixtureChange (applyOperation fixtureCatalog fixtureOrphaningOp).
Proof.
  intros [r [Hin Hmem]].
  simpl in Hin.
  destruct Hin as [H1 | [H2 | H3]].
  - subst r. simpl in Hmem. exact Hmem.
  - subst r. simpl in Hmem. exact Hmem.
  - exact H3.
Qed.

End UMST_Urge_NoWorkLost.
