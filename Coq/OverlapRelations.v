(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(**
  OverlapRelations (FORMAL-OVERLAP-RELATIONS):
  Exact Coq twin of Lean/OverlapRelations.lean, Agda/OverlapRelations.agda,
  and Haskell/UMST/OverlapRelations.hs.
    1. `duplicate_equivalence`: Duplicate is an equivalence relation.
    2. `composes_preorder`: Composes is reflexive and transitive (a preorder).
    3. `functional_overlap_symmetric`: FunctionalOverlap is symmetric and not transitive.
*)

From Stdlib Require Import QArith Lqa Arith.

Open Scope Q_scope.

(** Duplicate relation induced by a canonical key function. *)
Definition Duplicate {A K : Type} (key : A -> K) (a b : A) : Prop :=
  key a = key b.

(** 1. `overlap.duplicate_equivalence`: Duplicate is reflexive, symmetric, and transitive. *)
Theorem duplicate_equivalence {A K : Type} (key : A -> K) :
  (forall a, Duplicate key a a) /\
  (forall a b, Duplicate key a b -> Duplicate key b a) /\
  (forall a b c, Duplicate key a b -> Duplicate key b c -> Duplicate key a c).
Proof.
  unfold Duplicate. split; [| split].
  - intros a. exact eq_refl.
  - intros a b H. exact (eq_sym H).
  - intros a b c H1 H2. exact (eq_trans H1 H2).
Qed.

(** Composes preorder: every capability/requirement of a is met by b. *)
Definition Composes {A B : Type} (cap : A -> B -> Prop) (a b : A) : Prop :=
  forall k, cap a k -> cap b k.

(** 2. `overlap.composes_preorder`: Composes is reflexive and transitive. *)
Theorem composes_preorder {A B : Type} (cap : A -> B -> Prop) :
  (forall a, Composes cap a a) /\
  (forall a b c, Composes cap a b -> Composes cap b c -> Composes cap a c).
Proof.
  unfold Composes. split.
  - intros a k H. exact H.
  - intros a b c Hab Hbc k H. apply Hbc. apply Hab. exact H.
Qed.

(** Scored functional-overlap relation at threshold tau. *)
Definition FunctionalOverlap {A : Type} (score : A -> A -> Q) (tau : Q) (a b : A) : Prop :=
  tau <= score a b.

(** Three-point counterexample score on nat: 0-1 and 1-2 have score 1, 0-2 has score 0. *)
Definition cex_score (x y : nat) : Q :=
  if ((x =? 0) && (y =? 2))%bool || ((x =? 2) && (y =? 0))%bool then 0 else 1.

Lemma cex_score_sym (x y : nat) : cex_score x y == cex_score y x.
Proof.
  unfold cex_score.
  rewrite Bool.orb_comm.
  destruct (x =? 0), (y =? 2), (x =? 2), (y =? 0); reflexivity.
Qed.

(** 3. `overlap.functional_overlap_symmetric`: FunctionalOverlap is symmetric when score is
    symmetric, and cex_score witnesses that it is not transitive in general. *)
Theorem functional_overlap_symmetric {A : Type} (score : A -> A -> Q)
  (Hsym : forall a b, score a b == score b a) (tau : Q) :
  (forall a b, FunctionalOverlap score tau a b -> FunctionalOverlap score tau b a) /\
  (forall x y, cex_score x y == cex_score y x) /\
  FunctionalOverlap cex_score 1 0%nat 1%nat /\
  FunctionalOverlap cex_score 1 1%nat 2%nat /\
  ~ FunctionalOverlap cex_score 1 0%nat 2%nat.
Proof.
  repeat split.
  - intros a b H. unfold FunctionalOverlap in *. rewrite Hsym in H. exact H.
  - exact cex_score_sym.
  - unfold FunctionalOverlap, cex_score. simpl. lra.
  - unfold FunctionalOverlap, cex_score. simpl. lra.
  - unfold FunctionalOverlap, cex_score. simpl. lra.
Qed.
