(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(**
  UMST-Formal: Coq/UrgeReconcile.v

  Rocq/Coq twin of [Lean/Urge/Reconcile.lean].
  Meso acting Urge — BP II §5.2 / §13.02 both-way union-preserving reconcile
  with typed ContentConflict refusal when digests diverge on the same head id.
*)

From Stdlib Require Import Bool Arith List.
Import ListNotations.

Module UMST_Urge_Reconcile.

Record Head : Type := mkHead {
  head_id     : nat;
  head_digest : nat
}.

Record StateSummary : Type := mkStateSummary {
  ss_heads : list Head
}.

Definition advertises (s : StateSummary) (hid : nat) : Prop :=
  exists h, In h (ss_heads s) /\ head_id h = hid.

Definition digestsAgree (left right : StateSummary) (hid : nat) : Prop :=
  forall hL, In hL (ss_heads left) ->
  forall hR, In hR (ss_heads right) ->
    head_id hL = hid -> head_id hR = hid -> head_digest hL = head_digest hR.

Definition inUnion (left right : StateSummary) (hid : nat) : Prop :=
  advertises left hid \/ advertises right hid.

Definition unionPreserving (left right : StateSummary) : Prop :=
  (forall hid, advertises left hid -> inUnion left right hid) /\
  (forall hid, advertises right hid -> inUnion left right hid).

Theorem unionPreserving_trivial :
  forall (left right : StateSummary), unionPreserving left right.
Proof.
  intros left right.
  split.
  - intros hid h. left. exact h.
  - intros hid h. right. exact h.
Qed.

Definition contentConflict (left right : StateSummary) (hid : nat) : Prop :=
  exists hL, In hL (ss_heads left) /\
  exists hR, In hR (ss_heads right) /\
    head_id hL = hid /\ head_id hR = hid /\ head_digest hL <> head_digest hR.

Definition reconcileAdmissible (left right : StateSummary) : Prop :=
  forall hid, advertises left hid -> advertises right hid -> digestsAgree left right hid.

Theorem contentConflict_not_admissible :
  forall (left right : StateSummary) (hid : nat),
    contentConflict left right hid ->
    ~ reconcileAdmissible left right.
Proof.
  intros left right hid [hL [HinL [hR [HinR [HidL [HidR Hneq]]]]]] Hadm.
  assert (Hal : advertises left hid) by (exists hL; split; assumption).
  assert (Har : advertises right hid) by (exists hR; split; assumption).
  pose proof (Hadm hid Hal Har hL HinL hR HinR HidL HidR) as Hagree.
  exact (Hneq Hagree).
Qed.

Definition fixtureLeft : StateSummary :=
  mkStateSummary [mkHead 1 10; mkHead 2 20].

Definition fixtureRight : StateSummary :=
  mkStateSummary [mkHead 2 20; mkHead 3 30].

Definition fixtureConflictL : StateSummary :=
  mkStateSummary [mkHead 1 1].

Definition fixtureConflictR : StateSummary :=
  mkStateSummary [mkHead 1 9].

Theorem fixture_union_preserving :
  unionPreserving fixtureLeft fixtureRight.
Proof.
  exact (unionPreserving_trivial fixtureLeft fixtureRight).
Qed.

Theorem fixture_conflict_refused :
  contentConflict fixtureConflictL fixtureConflictR 1.
Proof.
  exists (mkHead 1 1). split; [left; reflexivity |].
  exists (mkHead 1 9). split; [left; reflexivity |].
  split; [reflexivity | split; [reflexivity | discriminate]].
Qed.

Theorem fixture_conflict_blocks_admit :
  ~ reconcileAdmissible fixtureConflictL fixtureConflictR.
Proof.
  exact (contentConflict_not_admissible fixtureConflictL fixtureConflictR 1 fixture_conflict_refused).
Qed.

End UMST_Urge_Reconcile.
