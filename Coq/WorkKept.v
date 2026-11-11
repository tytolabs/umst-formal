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
(*  orders attempts consistently with dominance. The work kept is counted *)
(*  by card, the number of distinct rows (nodup by the decidable equality *)
(*  of rows), which is the Lean Finset card of the same rows: a route     *)
(*  step satisfies the one inequality with slack the work redone, and the *)
(*  flow of work kept is curl-free and non-negative along dominance.      *)
(* ===================================================================== *)

From Stdlib Require Import List PeanoNat ZArith Lia Reals Lra.
Require Import UMSTFormal.EvidenceFormMeet.
Require UMSTFormal.GSetFold.
Require UMSTFormal.OwnershipFlow.
Require UMSTFormal.Process.
Require UMSTFormal.OneInequalitySecondLaw.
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

(** * The count of distinct kept rows *)

(** Rows have a decidable equality. *)
Definition Row_eq_dec (x y : Row) : {x = y} + {x <> y}.
Proof. unfold Row, GSetFold.Row in *. decide equality; first [apply (list_eq_dec Nat.eq_dec) | apply Nat.eq_dec]. Defined.

(** The number of distinct rows of a list: the Lean Finset card of the same rows. *)
Definition card (s : list Row) : nat := length (nodup Row_eq_dec s).

(** Membership as a boolean. *)
Definition memb (x : Row) (s : list Row) : bool := if in_dec Row_eq_dec x s then true else false.

Lemma memb_true (x : Row) (s : list Row) : memb x s = true <-> In x s.
Proof. unfold memb. destruct (in_dec Row_eq_dec x s); split; congruence || tauto. Qed.

Lemma memb_false (x : Row) (s : list Row) : negb (memb x s) = true <-> ~ In x s.
Proof. rewrite Bool.negb_true_iff. unfold memb. destruct (in_dec Row_eq_dec x s); split; congruence || tauto. Qed.

(** The rows of t not in s (Lean t \ s) and the rows of s in t (Lean s ∩ t). *)
Definition sdiff (t s : list Row) : list Row := filter (fun x => negb (memb x s)) t.
Definition inter (s t : list Row) : list Row := filter (fun x => memb x t) s.

(** A list whose rows lie in another has no more distinct rows. *)
Lemma card_sub (s t : list Row) : sub s t -> card s <= card t.
Proof.
  intro h. unfold card. apply NoDup_incl_length; [apply NoDup_nodup |].
  intros x hx. apply nodup_In. apply h. exact (proj1 (nodup_In _ _ _) hx).
Qed.

(** Lists with the same rows have the same count. *)
Lemma card_same (s t : list Row) : (forall x, In x s <-> In x t) -> card s = card t.
Proof.
  intro h. apply Nat.le_antisymm; apply card_sub; intros x hx; apply h; exact hx.
Qed.

Lemma nodup_filter (f : Row -> bool) (l : list Row) :
  nodup Row_eq_dec (filter f l) = filter f (nodup Row_eq_dec l).
Proof.
  induction l as [| x l IH]; [reflexivity |].
  simpl. destruct (f x) eqn:fx.
  - simpl. destruct (in_dec Row_eq_dec x (filter f l)) as [h | h];
      destruct (in_dec Row_eq_dec x l) as [h' | h'].
    + exact IH.
    + exfalso. apply h'. exact (proj1 (proj1 (filter_In f x l) h)).
    + exfalso. apply h. apply filter_In. split; assumption.
    + simpl. rewrite fx, IH. reflexivity.
  - destruct (in_dec Row_eq_dec x l); simpl; [exact IH | rewrite fx; exact IH].
Qed.

Lemma length_filter_partition (f : Row -> bool) (l : list Row) :
  length (filter f l) + length (filter (fun x => negb (f x)) l) = length l.
Proof. induction l as [| x l IH]; [reflexivity |]. simpl. destruct (f x); simpl; lia. Qed.

(** A filter splits the distinct rows into those it keeps and those it drops. *)
Lemma card_partition (f : Row -> bool) (l : list Row) :
  card l = card (filter f l) + card (filter (fun x => negb (f x)) l).
Proof. unfold card. rewrite !nodup_filter. symmetry. apply length_filter_partition. Qed.

(** |s ++ t| = |s| + |t \ s|. *)
Lemma card_app (s t : list Row) : card (s ++ t) = card s + card (sdiff t s).
Proof.
  rewrite (card_partition (fun x => memb x s) (s ++ t)). f_equal; apply card_same; intro x.
  - rewrite filter_In, in_app_iff, memb_true. tauto.
  - unfold sdiff. rewrite !filter_In, in_app_iff, memb_false. tauto.
Qed.

(** |t| = |t \ s| + |s ∩ t|. *)
Lemma card_sdiff_inter (s t : list Row) : card t = card (sdiff t s) + card (inter s t).
Proof.
  rewrite (card_partition (fun x => memb x s) t), Nat.add_comm. f_equal. apply card_same; intro x.
  unfold inter. rewrite !filter_In, !memb_true. tauto.
Qed.

(** Fixture: three rows with one repeated count two, as the Lean Finset of the same rows. *)
Example card_fixture : card [(1, []); (2, [1]); (1, [])] = 2.
Proof. reflexivity. Qed.

(** The account of a route on the work kept: the work it brings that was not kept, and the work it brings that was. *)
Definition account (r : Route) (s : list Row) : Account := mkAccount (card (sdiff (added r) s)) (card (inter s (added r))).

(** A route's account is its cardinality identity: dF is the growth of the work kept and W_in the work it brings. *)
Lemma route_account_card (r : Route) (s : list Row) :
  card (apply r s) = card s + deltaF (account r s) /\ workIn (account r s) = card (added r).
Proof.
  split.
  - unfold apply, account, deltaF; simpl. apply card_app.
  - unfold account, workIn; simpl. symmetry. apply card_sdiff_inter.
Qed.

(** * The one inequality of a route step *)

(** A route's step of the one inequality at a bath: dF the growth of the work kept, W_in the work brought, I = 0. *)
Definition step (bath : Process.HeatBath) (r : Route) (s : list Row) : OneInequalitySecondLaw.Step :=
  OneInequalitySecondLaw.mkStep bath (INR (card (apply r s)) - INR (card s))%R (INR (card (added r))) 0%R.

(** A route's step satisfies the one inequality dF <= W_in + k_B T I at I = 0, with slack the work redone, and two
    route steps at one bath chain by oneInequality_chain. *)
Theorem route_step_oneInequality (bath : Process.HeatBath) :
  (forall r s, OneInequalitySecondLaw.oneInequality (step bath r s) /\
     (OneInequalitySecondLaw.wIn (step bath r s) - OneInequalitySecondLaw.deltaF (step bath r s)
        = INR (dissipation (account r s)))%R) /\
  (forall r1 r2 s1 s2,
     OneInequalitySecondLaw.oneInequality (OneInequalitySecondLaw.chain (step bath r1 s1) (step bath r2 s2))).
Proof.
  assert (one : forall r s, OneInequalitySecondLaw.oneInequality (step bath r s) /\
     (OneInequalitySecondLaw.wIn (step bath r s) - OneInequalitySecondLaw.deltaF (step bath r s)
        = INR (dissipation (account r s)))%R).
  { intros r s. destruct (route_account_card r s) as [hk hw].
    remember (account r s) as a eqn:ha. clear ha.
    unfold workIn, deltaF, dissipation in *.
    unfold OneInequalitySecondLaw.oneInequality, step; simpl.
    rewrite hk, <- hw, !plus_INR.
    pose proof (pos_INR (redone a)).
    split; [rewrite Rmult_0_r; lra | lra]. }
  split; [exact one |].
  intros r1 r2 s1 s2. apply OneInequalitySecondLaw.oneInequality_chain; [reflexivity | apply one | apply one].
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

(** The flow of work kept, Y a b = |landed b| - |landed a|, is curl-free and non-negative along dominance, so Law 5
    ranks attempts by it consistently with dominance. *)
Theorem workFlow_curl_free_and_monotone :
  (forall i j k : Attempt,
     ((Z.of_nat (card (landed j)) - Z.of_nat (card (landed i))) + (Z.of_nat (card (landed k)) - Z.of_nat (card (landed j)))
      = Z.of_nat (card (landed k)) - Z.of_nat (card (landed i)))%Z) /\
  (forall a b : Attempt, Dominates b a -> (0 <= Z.of_nat (card (landed b)) - Z.of_nat (card (landed a)))%Z).
Proof.
  split.
  - intros i j k. lia.
  - intros a b [_ [_ hl]]. pose proof (card_sub _ _ hl). lia.
Qed.
