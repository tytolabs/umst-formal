(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ===================================================================== *)
(*  UMST-Formal: WorkKept.v                                               *)
(*                                                                        *)
(*  Twin of Lean/WorkKept.lean: the laws the family sort of failed        *)
(*  attempts relies on. An attempt carries the obligations it covers, its *)
(*  evidence grade and the landed work it kept (a GSetFold state); sets   *)
(*  are lists compared by membership. (1) Dominance is a partial order,   *)
(*  antisymmetric up to the same members and the same grade. (2) The      *)
(*  family join is the least upper bound in dominance, is monotone, and   *)
(*  the landed work of a join of two ledger folds holds the rows of the   *)
(*  fold of the ledgers laid end to end. (3) Every route and every        *)
(*  composite of routes keeps the work it starts with. (4) A step's       *)
(*  account has dF + D = W_in with D >= 0, accounts add under             *)
(*  composition and the work kept stays above the start. (5) A curl-free  *)
(*  comparison flow is skew and the gradient of its potential, which      *)
(*  orders attempts consistently with dominance.                          *)
(* ===================================================================== *)

From Stdlib Require Import List PeanoNat ZArith Lia.
Require Import UMSTFormal.EvidenceFormMeet.
Require UMSTFormal.GSetFold.
Require UMSTFormal.OwnershipFlow.
Import ListNotations.

(** * The grade order of the evidence meet *)

Definition gradeLe (b a : EvidenceForm) : Prop := meet b a = b.

Lemma gradeLe_refl (a : EvidenceForm) : gradeLe a a.
Proof. apply meet_idempotent. Qed.

Lemma gradeLe_trans (a b c : EvidenceForm) : gradeLe a b -> gradeLe b c -> gradeLe a c.
Proof.
  unfold gradeLe. intros h1 h2.
  rewrite <- h1 at 1. rewrite meet_associative, h2. exact h1.
Qed.

Lemma gradeLe_antisymm (a b : EvidenceForm) : gradeLe a b -> gradeLe b a -> a = b.
Proof.
  unfold gradeLe. intros h1 h2. rewrite <- h1, meet_commutative. exact h2.
Qed.

(** The join of two grades is OwnershipFlow.ejoin, the stronger of the two forms. *)
Notation gradeJoin := OwnershipFlow.ejoin.

Lemma gradeJoin_ub (a b : EvidenceForm) : gradeLe a (gradeJoin a b) /\ gradeLe b (gradeJoin a b).
Proof. unfold gradeLe. destruct a; destruct b; split; reflexivity. Qed.

Lemma gradeJoin_lub (a b c : EvidenceForm) : gradeLe a c -> gradeLe b c -> gradeLe (gradeJoin a b) c.
Proof. unfold OwnershipFlow.ejoin. destruct (Nat.leb (rank a) (rank b)); auto. Qed.

(** * Attempts and dominance *)

Definition Row := GSetFold.Row.

(** A set of members, compared by membership. *)
Definition sub {A : Type} (s t : list A) : Prop := forall x, In x s -> In x t.

Record Attempt := mkAttempt { obligations : list nat; grade : EvidenceForm; landed : list Row }.

(** a dominates b: it covers b's obligations, its grade is at least b's and its landed work contains b's. *)
Definition Dominates (a b : Attempt) : Prop :=
  sub (obligations b) (obligations a) /\ gradeLe (grade b) (grade a) /\ sub (landed b) (landed a).

(** Law 1: dominance is a partial order (antisymmetric up to the same members and the same grade). *)
Theorem dominance_partial_order :
  (forall a, Dominates a a) /\
  (forall a b c, Dominates a b -> Dominates b c -> Dominates a c) /\
  (forall a b, Dominates a b -> Dominates b a ->
     (forall x, In x (obligations a) <-> In x (obligations b)) /\ grade a = grade b /\
     (forall r, In r (landed a) <-> In r (landed b))).
Proof.
  split; [| split].
  - intro a. split; [| split]; [intros x h; exact h | apply gradeLe_refl | intros x h; exact h].
  - intros a b c [o1 [g1 l1]] [o2 [g2 l2]].
    split; [| split]; [intros x h; apply o1, o2, h | eapply gradeLe_trans; eauto | intros x h; apply l1, l2, h].
  - intros a b [o1 [g1 l1]] [o2 [g2 l2]].
    split; [| split]; [intro x; split; [apply o2 | apply o1] | apply gradeLe_antisymm; assumption
                      | intro x; split; [apply l2 | apply l1]].
Qed.

(** The family join: union of obligations, the stronger grade, union of landed work. *)
Definition join (a b : Attempt) : Attempt :=
  mkAttempt (obligations a ++ obligations b) (gradeJoin (grade a) (grade b)) (landed a ++ landed b).

Lemma join_ub (a b : Attempt) : Dominates (join a b) a /\ Dominates (join a b) b.
Proof.
  destruct (gradeJoin_ub (grade a) (grade b)) as [ga gb]. unfold Dominates, join, sub; simpl.
  split; (split; [| split]); try assumption; intros x h; apply in_or_app; auto.
Qed.

Lemma join_lub (a b c : Attempt) : Dominates c a -> Dominates c b -> Dominates c (join a b).
Proof.
  intros [oa [ga la]] [ob [gb lb]]. unfold Dominates, join, sub; simpl.
  split; [| split]; [| apply gradeJoin_lub; assumption |];
    intros x h; destruct (in_app_or _ _ _ h); auto.
Qed.

(** Law 2: the family join is the least upper bound in dominance (a join semilattice), it is monotone, and the
    landed work of the join of two ledger folds holds the rows of the fold of the ledgers laid end to end. *)
Theorem family_join_semilattice :
  (forall a b, Dominates (join a b) a /\ Dominates (join a b) b) /\
  (forall a b c, Dominates c a -> Dominates c b -> Dominates c (join a b)) /\
  (forall a a' b, Dominates a' a -> Dominates (join a' b) (join a b)) /\
  (forall (a b : Attempt) (xs ys : list Row),
     GSetFold.same (landed a) (GSetFold.fold xs) -> GSetFold.same (landed b) (GSetFold.fold ys) ->
     GSetFold.same (landed (join a b)) (GSetFold.fold (xs ++ ys))).
Proof.
  split; [exact join_ub | split; [exact join_lub | split]].
  - intros a a' b h. destruct (join_ub a' b) as [h1 h2]. apply join_lub; [| exact h2].
    destruct dominance_partial_order as [_ [tr _]]. exact (tr _ _ _ h1 h).
  - intros a b xs ys ha hb r. destruct (GSetFold.fold_append_join xs ys) as [hj _].
    unfold join; simpl. rewrite in_app_iff, (ha r), (hb r), (hj r). unfold GSetFold.join. rewrite in_app_iff. tauto.
Qed.

(** * Routes and the work-kept barrier *)

(** The three routes of the family sort: fold ledger rows, cite landed work, resume from kept work. *)
Inductive Route := RFold (rows : list Row) | RCite (work : list Row) | RResume (work : list Row).

Definition added (r : Route) : list Row :=
  match r with RFold rows => GSetFold.fold rows | RCite w => w | RResume w => w end.

Definition apply (r : Route) (s : list Row) : list Row := s ++ added r.

Definition applyAll (rs : list Route) (s : list Row) : list Row := fold_left (fun s r => apply r s) rs s.

Lemma applyAll_inflationary (rs : list Route) : forall s, sub s (applyAll rs s).
Proof.
  induction rs as [| r rs IH]; intros s x h; simpl; [exact h |].
  apply IH. unfold apply. apply in_or_app. left. exact h.
Qed.

(** Law 3: every route and every composite of routes keeps the work it starts with, so the safe set
    (the start is kept) is forward invariant. *)
Theorem route_barrier_invariant :
  (forall r s, sub s (apply r s)) /\
  (forall rs s, sub s (applyAll rs s)) /\
  (forall start rs s, sub start s -> sub start (applyAll rs s)).
Proof.
  split; [| split].
  - intros r s x h. unfold apply. apply in_or_app. left. exact h.
  - exact applyAll_inflationary.
  - intros start rs s h x hx. apply applyAll_inflationary. apply h. exact hx.
Qed.

(** * The account of a route step *)

Record Account := mkAccount { newlyKept : nat; redone : nat }.

Definition workIn (a : Account) : nat := newlyKept a + redone a.
Definition deltaF (a : Account) : nat := newlyKept a.
Definition dissipation (a : Account) : nat := redone a.
Definition chain (a b : Account) : Account := mkAccount (newlyKept a + newlyKept b) (redone a + redone b).

(** Law 4: dF + D = W_in with D >= 0, so dF <= W_in; accounts add under composition; the work kept never falls
    below the start. *)
Theorem route_account_one_inequality :
  (forall a, deltaF a + dissipation a = workIn a /\ deltaF a <= workIn a) /\
  (forall a b, workIn (chain a b) = workIn a + workIn b /\ deltaF (chain a b) = deltaF a + deltaF b /\
     dissipation (chain a b) = dissipation a + dissipation b) /\
  (forall start kept (accs : list Account), start <= kept ->
     start <= fold_left (fun k a => k + deltaF a) accs kept).
Proof.
  split; [| split].
  - intro a. unfold deltaF, dissipation, workIn. lia.
  - intros a b. unfold workIn, deltaF, dissipation, chain; simpl. lia.
  - intros start kept accs. revert kept.
    induction accs as [| a accs IH]; intros kept h; simpl; [exact h |]. apply IH. lia.
Qed.

(** * HodgeRank on a curl-free family *)

(** Law 5: a comparison flow curl-free on every triangle is skew, equals the gradient of its potential from any
    base attempt, and its potential orders attempts consistently with dominance (strictly along strict dominance). *)
Theorem hodge_gradient_consistent (Y : Attempt -> Attempt -> Z) (o : Attempt)
  (curl : forall i j k, (Y i j + Y j k = Y i k)%Z) :
  (forall i, Y i i = 0%Z) /\ (forall i j, (Y i j + Y j i = 0)%Z) /\ (forall i j, Y i j = (Y o j - Y o i)%Z) /\
  ((forall a b, Dominates b a -> (0 <= Y a b)%Z) -> forall a b, Dominates b a -> (Y o a <= Y o b)%Z) /\
  ((forall a b, Dominates b a -> ~ Dominates a b -> (0 < Y a b)%Z) ->
     forall a b, Dominates b a -> ~ Dominates a b -> (Y o a < Y o b)%Z).
Proof.
  assert (h0 : forall i, Y i i = 0%Z) by (intro i; pose proof (curl i i i); lia).
  split; [exact h0 | split; [| split; [| split]]].
  - intros i j. pose proof (curl i j i). pose proof (h0 i). lia.
  - intros i j. pose proof (curl o i j). lia.
  - intros hm a b hd. pose proof (curl o a b). pose proof (hm a b hd). lia.
  - intros hs a b hd hn. pose proof (curl o a b). pose proof (hs a b hd hn). lia.
Qed.
