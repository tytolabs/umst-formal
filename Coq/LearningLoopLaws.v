(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ===================================================================== *)
(*  UMST-Formal: LearningLoopLaws.v                                       *)
(*                                                                        *)
(*  Twin of Lean/LearningLoopLaws.lean: the laws the learning-loop        *)
(*  kernel of umst-adk relies on. (1) The evidence map onto the lattice   *)
(*  Unclaimed < Claimed < GuardPassed < Verified < Landed < MeterMoved    *)
(*  is monotone. (2) Outcome counts form a commutative monoid and the     *)
(*  fold is a homomorphism, so every reordering folds to the same counts. *)
(*  (3) The Beta(V+1, R+1) posterior depends on the counts alone and its  *)
(*  mean lies in (0, 1). (4) The barrier h_{k+1} >= (1 - g) h_k keeps h   *)
(*  above (1 - g)^k h_0 >= 0. (5) The clipped multiplicative step keeps   *)
(*  a distribution and moves each weight within the clip; the             *)
(*  largest-remainder apportionment keeps the total and moves each unit   *)
(*  count by less than one. (6) A verified evidence bit paid by an        *)
(*  erasure obeying SecondLaw costs at least k_B T ln 2. (7) The board    *)
(*  statistics: the verdict reducer keyed by the ucrs instant is order-   *)
(*  free, the Wilson interval of a binomial share contains the share and  *)
(*  an enclosure of its square root gives a containing interval, and      *)
(*  pareto_front is exactly the non-dominated set, invariant under        *)
(*  permutation of the pool.                                              *)
(*  Counts are compared pointwise, so no extensionality axiom enters.     *)
(* ===================================================================== *)

From Stdlib Require Import Reals Lra Lia List Permutation.
Import ListNotations.
Require Import UMSTFormal.Process UMSTFormal.CostOfInformation.

Open Scope R_scope.

(* ---------------------------------------------------------------- *)
(* 1. The evidence lattice                                            *)
(* ---------------------------------------------------------------- *)

Inductive Level : Type := Unclaimed | Claimed | GuardPassed | Verified | Landed | MeterMoved.

Definition rank (l : Level) : nat :=
  match l with
  | Unclaimed => 0 | Claimed => 1 | GuardPassed => 2 | Verified => 3 | Landed => 4 | MeterMoved => 5
  end.

Inductive ClaimStatus : Type := Open | Complete | RefusedClaim.

Inductive Outcome : Type := Refused | AtLevel (l : Level).

Record Evidence : Type := mkEvidence { guard : bool; verified : bool; landed : bool; moved : bool }.

Definition evidence_le (e f : Evidence) : Prop :=
  (guard e = true -> guard f = true) /\ (verified e = true -> verified f = true) /\
  (landed e = true -> landed f = true) /\ (moved e = true -> moved f = true).

Definition completeLevel (e : Evidence) : Level :=
  if verified e then (if landed e then (if moved e then MeterMoved else Landed) else Verified)
  else if guard e then GuardPassed else Claimed.

Definition levelOf (s : ClaimStatus) (e : Evidence) : Outcome :=
  match s with
  | RefusedClaim => Refused
  | Open => AtLevel Unclaimed
  | Complete => AtLevel (completeLevel e)
  end.

Definition outcome_le (a b : Outcome) : Prop :=
  match a, b with
  | Refused, Refused => True
  | AtLevel x, AtLevel y => (rank x <= rank y)%nat
  | _, _ => False
  end.

(** Law 1: more evidence never lowers the level of a COMPLETE claim. *)
Theorem completeLevel_monotone (e f : Evidence) :
  evidence_le e f -> (rank (completeLevel e) <= rank (completeLevel f))%nat.
Proof.
  destruct e as [g v l m], f as [g' v' l' m']. unfold evidence_le, completeLevel; simpl.
  intros [hg [hv [hl hm]]].
  destruct g, v, l, m, g', v', l', m'; simpl; try lia;
    first [ discriminate (hg eq_refl) | discriminate (hv eq_refl)
          | discriminate (hl eq_refl) | discriminate (hm eq_refl) ].
Qed.

(** Law 1, for every claim status. *)
Theorem levelOf_monotone (s : ClaimStatus) (e f : Evidence) :
  evidence_le e f -> outcome_le (levelOf s e) (levelOf s f).
Proof.
  intro h. destruct s; simpl; [lia | apply completeLevel_monotone; exact h | exact I].
Qed.

(* ---------------------------------------------------------------- *)
(* 2. Outcome counts                                                  *)
(* ---------------------------------------------------------------- *)

Section Counts.

Variable K : Type.

Definition Counts := K -> nat.

Definition czero : Counts := fun _ => 0%nat.

Definition combine (a b : Counts) : Counts := fun k => (a k + b k)%nat.

Theorem combine_assoc (a b c : Counts) (k : K) : combine (combine a b) c k = combine a (combine b c) k.
Proof. unfold combine. lia. Qed.

Theorem combine_comm (a b : Counts) (k : K) : combine a b k = combine b a k.
Proof. unfold combine. lia. Qed.

Theorem zero_combine (a : Counts) (k : K) : combine czero a k = a k.
Proof. reflexivity. Qed.

Theorem combine_zero (a : Counts) (k : K) : combine a czero k = a k.
Proof. unfold combine, czero. lia. Qed.

(** The fold from the identity, left to right (OutcomeCounts::fold). *)
Definition cfold (xs : list Counts) : Counts := fold_left combine xs czero.

Lemma fold_left_combine (xs : list Counts) : forall (acc : Counts) (k : K),
  fold_left combine xs acc k = (acc k + cfold xs k)%nat.
Proof.
  induction xs as [| x xs IH]; intros acc k; [unfold cfold; simpl; unfold czero; lia |].
  unfold cfold. simpl. rewrite (IH (combine acc x)), (IH (combine czero x)). unfold combine, czero. lia.
Qed.

Theorem fold_cons (x : Counts) (xs : list Counts) (k : K) : cfold (x :: xs) k = (x k + cfold xs k)%nat.
Proof. unfold cfold at 1. simpl. rewrite fold_left_combine. reflexivity. Qed.

(** Law 2: the fold is a monoid homomorphism from lists under append. *)
Theorem fold_append (xs ys : list Counts) (k : K) : cfold (xs ++ ys) k = (cfold xs k + cfold ys k)%nat.
Proof. unfold cfold at 1. rewrite fold_left_app, fold_left_combine. reflexivity. Qed.

(** Law 2: every reordering of the rows folds to the same counts. *)
Theorem fold_perm (xs ys : list Counts) : Permutation xs ys -> forall k, cfold xs k = cfold ys k.
Proof.
  intro h. induction h as [| x l l' _ IH | x y l | l l' l'' _ IH1 _ IH2]; intro k.
  - reflexivity.
  - rewrite !fold_cons, IH. reflexivity.
  - rewrite !fold_cons. lia.
  - rewrite IH1, IH2. reflexivity.
Qed.

(* ---------------------------------------------------------------- *)
(* 3. The Beta posterior                                              *)
(* ---------------------------------------------------------------- *)

Definition keySum (keys : list K) (c : Counts) : nat := fold_right (fun k acc => (c k + acc)%nat) 0%nat keys.

Lemma keySum_ext (keys : list K) (c d : Counts) : (forall k, c k = d k) -> keySum keys c = keySum keys d.
Proof. intro h. induction keys as [| k ks IH]; simpl; [reflexivity | rewrite h, IH; reflexivity]. Qed.

(** The Beta(V+1, R+1) posterior mean as numerator and denominator (outcome.rs posterior). *)
Definition posterior (vKeys rKeys : list K) (c : Counts) : nat * nat :=
  ((keySum vKeys c + 1)%nat, (keySum vKeys c + keySum rKeys c + 2)%nat).

(** Law 3: the posterior of a lane is the same for every order of its rows. *)
Theorem posterior_perm (vKeys rKeys : list K) (xs ys : list Counts) :
  Permutation xs ys -> posterior vKeys rKeys (cfold xs) = posterior vKeys rKeys (cfold ys).
Proof.
  intro h. unfold posterior.
  rewrite (keySum_ext vKeys _ _ (fold_perm xs ys h)), (keySum_ext rKeys _ _ (fold_perm xs ys h)). reflexivity.
Qed.

(** Law 3: the posterior mean lies strictly between 0 and 1. *)
Theorem posterior_mean_mem (vKeys rKeys : list K) (c : Counts) :
  0 < INR (fst (posterior vKeys rKeys c)) / INR (snd (posterior vKeys rKeys c)) /\
  INR (fst (posterior vKeys rKeys c)) / INR (snd (posterior vKeys rKeys c)) < 1.
Proof.
  unfold posterior; simpl.
  set (v := keySum vKeys c). set (r := keySum rKeys c).
  assert (hn : 0 < INR (v + 1)) by (apply lt_0_INR; lia).
  assert (hd : 0 < INR (v + r + 2)) by (apply lt_0_INR; lia).
  assert (hlt : INR (v + 1) < INR (v + r + 2)) by (apply lt_INR; lia).
  split.
  - apply Rdiv_lt_0_compat; assumption.
  - apply (Rmult_lt_reg_r (INR (v + r + 2))); [exact hd |].
    unfold Rdiv. rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l by lra. exact hlt.
Qed.

End Counts.

(* ---------------------------------------------------------------- *)
(* 4. The control barrier                                             *)
(* ---------------------------------------------------------------- *)

Theorem barrier_step_nonneg (g x y : R) : g <= 1 -> 0 <= x -> (1 - g) * x <= y -> 0 <= y.
Proof. intros hg hx hs. assert (0 <= (1 - g) * x) by (apply Rmult_le_pos; lra). lra. Qed.

(** Law 4: under h (k+1) >= (1 - g) h k, h stays above the geometric floor. *)
Theorem barrier_floor (h : nat -> R) (g : R) :
  g <= 1 -> (forall k, (1 - g) * h k <= h (S k)) -> forall k, (1 - g) ^ k * h 0%nat <= h k.
Proof.
  intros hg hs k. induction k as [| k IH]; [simpl; lra |].
  simpl. rewrite Rmult_assoc.
  apply Rle_trans with ((1 - g) * h k); [apply Rmult_le_compat_l; lra | apply hs].
Qed.

(** Law 4: the safe set h >= 0 is forward invariant. *)
Theorem barrier_forward_invariant (h : nat -> R) (g : R) :
  g <= 1 -> (forall k, (1 - g) * h k <= h (S k)) -> 0 <= h 0%nat -> forall k, 0 <= h k.
Proof.
  intros hg hs h0 k. apply Rle_trans with ((1 - g) ^ k * h 0%nat).
  - apply Rmult_le_pos; [apply pow_le; lra | exact h0].
  - exact (barrier_floor h g hg hs k).
Qed.

(* ---------------------------------------------------------------- *)
(* 5. The clipped multiplicative step and the apportionment           *)
(* ---------------------------------------------------------------- *)

(** The clamp of the runtime (ppo_clipped_step.rs clamp). *)
Definition clamp (lo hi v : R) : R :=
  if Rlt_dec v lo then lo else if Rlt_dec hi v then hi else v.

Theorem clamp_mem (lo hi v : R) : lo <= hi -> lo <= clamp lo hi v <= hi.
Proof. intro h. unfold clamp. destruct (Rlt_dec v lo); [lra |]. destruct (Rlt_dec hi v); lra. Qed.

(** An arm: its weight and its clamped relative change. *)
Definition scaledW (a : R * R) : R := fst a * (1 + snd a).

Definition sumW (l : list (R * R)) : R := fold_right (fun a acc => fst a + acc) 0 l.

Definition sumScaled (l : list (R * R)) : R := fold_right (fun a acc => scaledW a + acc) 0 l.

Definition ppoStep (l : list (R * R)) : list R := map (fun a => scaledW a / sumScaled l) l.

Definition ArmsOk (clip : R) (l : list (R * R)) : Prop :=
  Forall (fun a => 0 <= fst a /\ - clip <= snd a /\ snd a <= clip) l.

(** Law 5: before renormalisation each weight moves by at most the clip times itself. *)
Theorem scaled_move (clip : R) (a : R * R) :
  0 <= fst a -> - clip <= snd a -> snd a <= clip ->
  - (clip * fst a) <= scaledW a - fst a /\ scaledW a - fst a <= clip * fst a.
Proof. intros hw hlo hhi. unfold scaledW. split; nra. Qed.

Lemma sumScaled_mem (clip : R) (l : list (R * R)) :
  ArmsOk clip l -> (1 - clip) * sumW l <= sumScaled l /\ sumScaled l <= (1 + clip) * sumW l.
Proof.
  induction l as [| a l IH]; intro h; [simpl; lra |].
  inversion h as [| ? ? [hw [hlo hhi]] hl]; subst.
  destruct (IH hl) as [ih1 ih2]. destruct (scaled_move clip a hw hlo hhi) as [hm1 hm2].
  simpl. split; nra.
Qed.

Lemma sum_map_div (l : list (R * R)) (S : R) :
  fold_right Rplus 0 (map (fun a => scaledW a / S) l) = sumScaled l / S.
Proof. induction l as [| a l IH]; simpl; [unfold Rdiv; ring | rewrite IH; unfold Rdiv; ring]. Qed.

(** Law 5: the step of a distribution is a distribution. *)
Theorem ppoStep_simplex (clip : R) (l : list (R * R)) :
  clip < 1 -> ArmsOk clip l -> sumW l = 1 ->
  Forall (fun x => 0 <= x) (ppoStep l) /\ fold_right Rplus 0 (ppoStep l) = 1.
Proof.
  intros hc h hs. destruct (sumScaled_mem clip l h) as [h1 _]. rewrite hs in h1.
  assert (hS : 0 < sumScaled l) by lra.
  split.
  - unfold ppoStep. apply Forall_map. eapply Forall_impl; [| exact h].
    intros a [hw [hlo _]]. unfold scaledW, Rdiv.
    apply Rmult_le_pos; [apply Rmult_le_pos; lra | apply Rlt_le, Rinv_0_lt_compat; exact hS].
  - unfold ppoStep. rewrite sum_map_div. field. lra.
Qed.

(** Law 5: each normalised weight stays within the ratio (1 + clip)/(1 - clip) of its predecessor. *)
Theorem ppoStep_ratio (clip : R) (l : list (R * R)) :
  clip < 1 -> ArmsOk clip l -> sumW l = 1 ->
  forall a, In a l ->
    (1 - clip) * fst a <= (1 + clip) * (scaledW a / sumScaled l) /\
    (1 - clip) * (scaledW a / sumScaled l) <= (1 + clip) * fst a.
Proof.
  intros hc h hs a ha. destruct (sumScaled_mem clip l h) as [h1 h2]. rewrite hs in h1, h2.
  assert (hS : 0 < sumScaled l) by lra.
  destruct (proj1 (Forall_forall _ l) h a ha) as [hw [hlo hhi]].
  destruct (scaled_move clip a hw hlo hhi) as [hm1 hm2].
  set (v := scaledW a / sumScaled l).
  assert (hv : 0 <= v).
  { unfold v, scaledW, Rdiv. apply Rmult_le_pos; [apply Rmult_le_pos; lra | apply Rlt_le, Rinv_0_lt_compat; lra]. }
  assert (hdef : v * sumScaled l = scaledW a) by (unfold v; field; lra).
  assert (hup : v * sumScaled l <= v * (1 + clip)) by (apply Rmult_le_compat_l; lra).
  assert (hdn : v * (1 - clip) <= v * sumScaled l) by (apply Rmult_le_compat_l; lra).
  split; nra.
Qed.

(** A unit of the apportionment: the scaled weight, its floor and whether it receives one missing unit. *)
Definition bump (b : bool) : nat := if b then 1%nat else 0%nat.

Definition apportioned (p : R * (nat * bool)) : nat := (fst (snd p) + bump (snd (snd p)))%nat.

Definition natSum (l : list nat) : nat := fold_right Nat.add 0%nat l.

Definition FloorsOk (l : list (R * (nat * bool))) : Prop :=
  Forall (fun p => INR (fst (snd p)) <= fst p /\ fst p < INR (fst (snd p)) + 1) l.

(** A bump goes only to a positive remainder (the largest-remainder order gives one). *)
Definition BumpsPositive (l : list (R * (nat * bool))) : Prop :=
  Forall (fun p => snd (snd p) = true -> INR (fst (snd p)) < fst p) l.

(** Law 5: the apportioned total is the floors' total plus the bumps. *)
Theorem apportion_sum (l : list (R * (nat * bool))) :
  natSum (map apportioned l) = (natSum (map (fun p => fst (snd p)) l) + natSum (map (fun p => bump (snd (snd p))) l))%nat.
Proof. induction l as [| p l IH]; simpl; [reflexivity | unfold apportioned at 1; rewrite IH; lia]. Qed.

(** Law 5: each apportioned count is within one of its scaled weight. *)
Theorem apportion_close (l : list (R * (nat * bool))) :
  FloorsOk l -> BumpsPositive l -> forall p, In p l -> fst p - 1 < INR (apportioned p) < fst p + 1.
Proof.
  intros hf hb p hp.
  destruct (proj1 (Forall_forall _ l) hf p hp) as [h1 h2].
  pose proof (proj1 (Forall_forall _ l) hb p hp) as hpos.
  destruct p as [x [f b]]; simpl in *. unfold apportioned; simpl. rewrite plus_INR.
  destruct b; simpl; [pose proof (hpos eq_refl); lra | lra].
Qed.

Definition sumX (l : list (R * (nat * bool))) : R := fold_right (fun p acc => fst p + acc) 0 l.

Definition sumF (l : list (R * (nat * bool))) : nat := natSum (map (fun p => fst (snd p)) l).

Lemma apportion_missing_le (l : list (R * (nat * bool))) : FloorsOk l -> sumX l - INR (sumF l) <= INR (length l).
Proof.
  induction l as [| p l IH]; intro hf; [unfold sumX, sumF; simpl; lra |].
  inversion hf as [| ? ? [h1 h2] hl]; subst. pose proof (IH hl) as ih.
  unfold sumX, sumF, natSum in *. cbn [fold_right map length] in *. rewrite plus_INR, S_INR. lra.
Qed.

(** Law 5: the missing units are fewer than the arms. *)
Theorem apportion_missing_lt (l : list (R * (nat * bool))) :
  FloorsOk l -> l <> [] -> sumX l - INR (sumF l) < INR (length l).
Proof.
  destruct l as [| p l]; intros hf hne; [contradiction |].
  inversion hf as [| ? ? [h1 h2] hl]; subst. pose proof (apportion_missing_le l hl) as ih.
  unfold sumX, sumF, natSum in *. cbn [fold_right map length] in *. rewrite plus_INR, S_INR. lra.
Qed.

(* ---------------------------------------------------------------- *)
(* 6. One verified evidence bit costs at least k_B T ln 2             *)
(* ---------------------------------------------------------------- *)

(** The bits a close counts as evidence: its claimed bits from the Verified level up. *)
Definition countedBits (s : ClaimStatus) (e : Evidence) (bits : nat) : nat :=
  match levelOf s e with
  | AtLevel l => if Nat.leb 3 (rank l) then bits else 0%nat
  | Refused => 0%nat
  end.

Lemma countedBits_le (s : ClaimStatus) (e : Evidence) (bits : nat) : (countedBits s e bits <= bits)%nat.
Proof. unfold countedBits. destruct (levelOf s e); [lia | destruct (Nat.leb 3 (rank l)); lia]. Qed.

Lemma ln2_pos : 0 < ln 2.
Proof. rewrite <- ln_1. apply ln_increasing; lra. Qed.

(** Law 6: the counted evidence bits of a close paid by an erasure of its bits obeying SecondLaw cost at least
    k_B T ln 2 each. *)
Theorem countedBits_cost (s : ClaimStatus) (e : Evidence) (b : HeatBath) (W : R) (bits : nat)
  (hn : (0 < 2 ^ bits)%nat) :
  SecondLaw (erase (mkErasure b W)) (transformation (uniformN (2 ^ bits) hn) (diracN (2 ^ bits - 1))) ->
  INR (countedBits s e bits) * (kB * bathTemp b * ln 2) <= kB * W.
Proof.
  intro h. pose proof (bitErasure_cost b W bits hn h) as hc.
  assert (hL : 0 <= kB * bathTemp b * ln 2).
  { pose proof kB_pos. pose proof (bathTemp_pos b). pose proof ln2_pos.
    apply Rmult_le_pos; [apply Rmult_le_pos |]; lra. }
  apply Rle_trans with (INR bits * (kB * bathTemp b * ln 2)); [| exact hc].
  apply Rmult_le_compat_r; [exact hL | apply le_INR, countedBits_le].
Qed.

(** Law 6: a verified close of at least one evidence bit, paid by an erasure of its bits obeying SecondLaw, spends
    honestly (honest_spend_of_secondLaw) and pays at least one Landauer bit energy k_B T ln 2. *)
Theorem verified_bit_costs_landauer (e : Evidence) (b : HeatBath) (W : R) (bits : nat) (hn : (0 < 2 ^ bits)%nat) :
  verified e = true -> (1 <= bits)%nat ->
  SecondLaw (erase (mkErasure b W)) (transformation (uniformN (2 ^ bits) hn) (diracN (2 ^ bits - 1))) ->
  countedBits Complete e bits = bits /\ honest_spend (bathTemp b) (INR bits) (kB * W) /\
  kB * bathTemp b * ln 2 <= kB * W.
Proof.
  intros hv hbits h.
  assert (hcount : countedBits Complete e bits = bits).
  { destruct e as [g v l m]; simpl in hv; subst v. unfold countedBits; simpl.
    destruct l, m; reflexivity. }
  pose proof (honest_spend_of_secondLaw b W bits hn h) as hh.
  split; [exact hcount | split; [exact hh |]].
  unfold honest_spend in hh.
  assert (hL : 0 <= kB * bathTemp b * ln 2).
  { pose proof kB_pos. pose proof (bathTemp_pos b). pose proof ln2_pos.
    apply Rmult_le_pos; [apply Rmult_le_pos |]; lra. }
  assert (h1 : 1 <= INR bits) by (change 1 with (INR 1); apply le_INR; exact hbits).
  nra.
Qed.

(* ---------------------------------------------------------------- *)
(* 7. Board statistics: verdict reducer, binomial enclosure, Pareto front *)
(* ---------------------------------------------------------------- *)

Section VerdictReducer.

Variable C : Type.
Variable C_eq_dec : forall a b : C, {a = b} + {a <> b}.

(** The ordering key of a verdict row: the ucrs sequence of its instant, then the verdict code (VERIFIED,
    CORRECTED, REWORK as 0, 1, 2); the key 0 is the empty ledger. *)
Definition verdictKey (seq code : nat) : nat := (3 * seq + code + 1)%nat.

(** A later instant has a larger key whatever the verdict codes. *)
Theorem verdictKey_lt_of_seq_lt (s s' a b : nat) :
  (a < 3)%nat -> (s < s')%nat -> (verdictKey s a < verdictKey s' b)%nat.
Proof. unfold verdictKey. lia. Qed.

(** The key determines the instant and the verdict. *)
Theorem verdictKey_inj (s s' a b : nat) :
  (a < 3)%nat -> (b < 3)%nat -> verdictKey s a = verdictKey s' b -> s = s' /\ a = b.
Proof. unfold verdictKey. lia. Qed.

(** The last verdict key of a cell: the greatest key among its rows, 0 when it has none. *)
Definition lastKey (c : C) (rows : list (C * nat)) : nat :=
  fold_right (fun r acc => if C_eq_dec (fst r) c then Nat.max (snd r) acc else acc) 0%nat rows.

(** Law 7a: any reordering of the verdict ledger gives the same last verdict per cell. *)
Theorem verdict_reducer_order_free (c : C) (xs ys : list (C * nat)) :
  Permutation xs ys -> lastKey c xs = lastKey c ys.
Proof.
  intro h. induction h as [| x l l' _ IH | x y l | l l' l'' _ IH1 _ IH2]; unfold lastKey in *; simpl in *.
  - reflexivity.
  - rewrite IH. reflexivity.
  - destruct (C_eq_dec (fst y) c); destruct (C_eq_dec (fst x) c); lia.
  - rewrite IH1, IH2. reflexivity.
Qed.

(** The reducer bounds every row of the cell from above. *)
Theorem le_lastKey (c : C) (xs : list (C * nat)) (r : C * nat) :
  In r xs -> fst r = c -> (snd r <= lastKey c xs)%nat.
Proof.
  induction xs as [| x xs IH]; intros hr hc; [contradiction |].
  unfold lastKey in *; simpl.
  destruct hr as [hr | hr].
  - subst x. destruct (C_eq_dec (fst r) c) as [_ | hne]; [lia | contradiction].
  - specialize (IH hr hc).
    destruct (C_eq_dec (fst x) c); lia.
Qed.

(** A fold from any starting key is the greater of that key and the reducer of the rows. *)
Lemma lastKey_acc (c : C) (a : nat) (xs : list (C * nat)) :
  fold_right (fun r acc => if C_eq_dec (fst r) c then Nat.max (snd r) acc else acc) a xs
  = Nat.max a (lastKey c xs).
Proof.
  induction xs as [| x xs IH]; unfold lastKey in *; simpl in *.
  - lia.
  - rewrite IH. destruct (C_eq_dec (fst x) c); lia.
Qed.

(** Law 7c: reading the whole verdict ledger a second time leaves the last verdict of every cell unchanged. *)
Theorem verdict_reducer_replay_idempotent (c : C) (xs : list (C * nat)) :
  lastKey c (xs ++ xs) = lastKey c xs.
Proof.
  unfold lastKey at 1. rewrite fold_right_app. rewrite lastKey_acc. unfold lastKey. lia.
Qed.

End VerdictReducer.

Section BinomialEnclosure.

(** The squared half-width of the Wilson interval before scaling, for the share p, u = 1/n and the quantile z:
    p(1 - p)u + z^2 u^2 / 4. *)
Definition wilsonVar (p u z : R) : R := p * (1 - p) * u + z ^ 2 * u ^ 2 / 4.

(** The Wilson centre (p + z^2 u / 2) / (1 + z^2 u) and the weight z / (1 + z^2 u). *)
Definition wilsonCentre (p u z : R) : R := (p + z ^ 2 * u / 2) / (1 + z ^ 2 * u).
Definition wilsonWeight (u z : R) : R := z / (1 + z ^ 2 * u).

Lemma sq_le_bounds (x y : R) : 0 <= y -> x * x <= y * y -> -y <= x /\ x <= y.
Proof. intros hy h. split; nra. Qed.

(** Law 7b: for every share p in [0,1], every u = 1/n > 0 and quantile z >= 0, the exact Wilson interval
    centre -+ weight s (s^2 = wilsonVar) contains the share, and any enclosure su >= s of the square root
    (wilsonVar <= su^2) gives a computed interval containing the exact one. The coverage of the share at level
    1 - alpha is not claimed here (Clopper and Pearson, Biometrika 26(4), 1934). *)
Theorem binomial_enclosure_contains_bound (p u z s su : R) :
  0 <= p -> p <= 1 -> 0 < u -> 0 <= z -> 0 <= s -> s * s = wilsonVar p u z -> 0 <= su ->
  wilsonVar p u z <= su * su ->
  s <= su /\
  wilsonCentre p u z - wilsonWeight u z * su <= wilsonCentre p u z - wilsonWeight u z * s /\
  wilsonCentre p u z - wilsonWeight u z * s <= p /\
  p <= wilsonCentre p u z + wilsonWeight u z * s /\
  wilsonCentre p u z + wilsonWeight u z * s <= wilsonCentre p u z + wilsonWeight u z * su.
Proof.
  intros hp0 hp1 hu hz hs hsq hsu hsuq.
  set (A := 1 + z ^ 2 * u).
  assert (hA : 0 < A) by (unfold A; nra).
  set (c := wilsonCentre p u z). set (w := wilsonWeight u z).
  assert (hA0 : 1 + z ^ 2 * u <> 0) by (unfold A in hA; lra).
  assert (hc : A * c = p + z ^ 2 * u / 2) by (unfold c, wilsonCentre, A; field; exact hA0).
  assert (hw : A * w = z) by (unfold w, wilsonWeight, A; field; exact hA0).
  assert (hw0 : 0 <= w).
  { destruct (Rle_or_lt 0 w) as [h | h]; [exact h |]. nra. }
  assert (hss : s <= su).
  { destruct (Rle_or_lt s su) as [h | h]; [exact h |]. nra. }
  (* A (p - c) = z^2 u (p - 1/2) and A (w s) = z s *)
  assert (hx : A * (p - c) = z ^ 2 * u * (p - 1 / 2)) by (unfold A in *; nra).
  assert (hy : A * (w * s) = z * s) by (rewrite <- hw; ring).
  assert (hnum : (z ^ 2 * u * (p - 1 / 2)) * (z ^ 2 * u * (p - 1 / 2)) <= (z * s) * (z * s)).
  { assert (e1 : (z * s) * (z * s) = z ^ 2 * wilsonVar p u z) by (rewrite <- hsq; ring).
    assert (e2 : z ^ 2 * wilsonVar p u z - (z ^ 2 * u * (p - 1 / 2)) * (z ^ 2 * u * (p - 1 / 2))
                 = z ^ 2 * (p * (1 - p)) * u * (1 + z ^ 2 * u)) by (unfold wilsonVar; field).
    assert (h0 : 0 <= z ^ 2 * (p * (1 - p)) * u * (1 + z ^ 2 * u)).
    { assert (0 <= p * (1 - p)) by nra.
      assert (0 <= z ^ 2) by nra.
      repeat apply Rmult_le_pos; try lra; try nra. }
    lra. }
  assert (hsqle : (p - c) * (p - c) <= (w * s) * (w * s)).
  { assert (h1 : (A * (p - c)) * (A * (p - c)) <= (A * (w * s)) * (A * (w * s))).
    { rewrite hx, hy. exact hnum. }
    assert (h2 : (A * A) * ((p - c) * (p - c)) <= (A * A) * ((w * s) * (w * s))) by nra.
    apply Rmult_le_reg_l with (r := A * A); [nra | exact h2]. }
  destruct (sq_le_bounds (p - c) (w * s) (Rmult_le_pos _ _ hw0 hs) hsqle) as [hb1 hb2].
  assert (hm : w * s <= w * su) by (apply Rmult_le_compat_l; assumption).
  repeat split; try lra.
Qed.

End BinomialEnclosure.

Section ParetoFront.

(** a is no worse than b on every objective (all minimised; vectors of different length are not comparable). *)
Fixpoint leAll (a b : list nat) : bool :=
  match a, b with
  | [], [] => true
  | x :: xs, y :: ys => Nat.leb x y && leAll xs ys
  | _, _ => false
  end.

(** a is strictly better than b on at least one objective. *)
Fixpoint anyLt (a b : list nat) : bool :=
  match a, b with
  | x :: xs, y :: ys => Nat.ltb x y || anyLt xs ys
  | _, _ => false
  end.

(** a dominates b: no worse on every objective and strictly better on at least one. *)
Definition dominates (a b : list nat) : bool := leAll a b && anyLt a b.

Definition undominated (xs : list (list nat)) (x : list nat) : bool :=
  forallb (fun y => negb (dominates y x)) xs.

(** The Pareto front of a pool: its non-dominated members, in pool order. *)
Definition paretoFront (xs : list (list nat)) : list (list nat) := filter (undominated xs) xs.

Theorem dominates_irrefl (a : list nat) : dominates a a = false.
Proof.
  induction a as [| x xs IH]; [reflexivity |].
  unfold dominates in *; simpl in *.
  destruct (Nat.leb x x) eqn:e1; simpl.
  - rewrite Nat.ltb_irrefl. simpl. destruct (leAll xs xs); [exact IH | reflexivity].
  - exfalso. rewrite Nat.leb_refl in e1. discriminate.
Qed.

(** The front is exactly the non-dominated members of the pool. *)
Theorem mem_paretoFront (xs : list (list nat)) (x : list nat) :
  In x (paretoFront xs) <-> In x xs /\ forall y, In y xs -> dominates y x = false.
Proof.
  unfold paretoFront, undominated. rewrite filter_In, forallb_forall.
  split; intros [h1 h2]; split; try exact h1; intros y hy; specialize (h2 y hy).
  - apply Bool.negb_true_iff in h2. exact h2.
  - rewrite h2. reflexivity.
Qed.

(** No member of the front dominates another. *)
Theorem paretoFront_antichain (xs : list (list nat)) (x y : list nat) :
  In x (paretoFront xs) -> In y (paretoFront xs) -> dominates y x = false.
Proof.
  intros hx hy. apply mem_paretoFront in hx as [_ hx]. apply mem_paretoFront in hy as [hy _].
  exact (hx y hy).
Qed.

Lemma undominated_perm (xs ys : list (list nat)) :
  Permutation xs ys -> forall x, undominated xs x = undominated ys x.
Proof.
  intros h x. unfold undominated.
  apply Bool.eq_iff_eq_true. rewrite !forallb_forall.
  split; intros H y hy; apply H.
  - exact (Permutation_in y (Permutation_sym h) hy).
  - exact (Permutation_in y h hy).
Qed.

Lemma permutation_filter (f : list nat -> bool) (l l' : list (list nat)) :
  Permutation l l' -> Permutation (filter f l) (filter f l').
Proof.
  intro h. induction h as [| x l l' _ IH | x y l | l l' l'' _ IH1 _ IH2]; simpl.
  - apply perm_nil.
  - destruct (f x); [apply perm_skip; exact IH | exact IH].
  - destruct (f y), (f x); [apply perm_swap | apply Permutation_refl | apply Permutation_refl | apply Permutation_refl].
  - exact (perm_trans IH1 IH2).
Qed.

(** A reordering of the pool reorders the front. *)
Theorem paretoFront_perm (xs ys : list (list nat)) :
  Permutation xs ys -> Permutation (paretoFront xs) (paretoFront ys).
Proof.
  intro h. unfold paretoFront.
  assert (e : filter (undominated xs) ys = filter (undominated ys) ys).
  { apply filter_ext_in. intros x _. apply undominated_perm. exact h. }
  rewrite <- e. apply permutation_filter. exact h.
Qed.

(** Law 7c: pareto_front returns exactly the non-dominated members, no member dominates another, and the front
    is invariant under permutation of the pool. *)
Theorem pareto_front_exact_perm_invariant :
  (forall xs x, In x (paretoFront xs) <-> In x xs /\ forall y, In y xs -> dominates y x = false) /\
  (forall xs x y, In x (paretoFront xs) -> In y (paretoFront xs) -> dominates y x = false) /\
  (forall xs ys, Permutation xs ys -> Permutation (paretoFront xs) (paretoFront ys)).
Proof.
  split; [exact mem_paretoFront |]. split; [exact paretoFront_antichain | exact paretoFront_perm].
Qed.

End ParetoFront.

(* ---------------------------------------------------------------- *)
(* 8. Parity completion lemmas (fold_nil, lastKey_append,           *)
(*    barrier_floor_tendsto_zero)                                   *)
(* ---------------------------------------------------------------- *)

Theorem fold_nil (K : Type) (k : K) : cfold K [] k = czero K k.
Proof. reflexivity. Qed.

Theorem lastKey_append (C : Type) (eq_dec : forall a b : C, {a = b} + {a <> b})
    (c : C) (xs ys : list (C * nat)) :
  lastKey C eq_dec c (xs ++ ys) = Nat.max (lastKey C eq_dec c ys) (lastKey C eq_dec c xs).
Proof.
  unfold lastKey at 1. rewrite fold_right_app. rewrite lastKey_acc. reflexivity.
Qed.

Theorem barrier_floor_tendsto_zero (h0 g : R) (hg0 : 0 < g) (hg1 : g < 1) :
  Un_cv (fun k : nat => (1 - g) ^ k * h0) 0.
Proof.
  intros eps Heps.
  destruct (Req_dec h0 0) as [Hh0 | Hh0].
  - exists 0%nat. intros k _. subst h0.
    unfold R_dist. rewrite Rmult_0_r, Rminus_0_r, Rabs_R0. exact Heps.
  - assert (Habs : Rabs (1 - g) < 1).
    { rewrite Rabs_right; lra. }
    assert (Hpos : 0 < Rabs h0) by (apply Rabs_pos_lt; exact Hh0).
    assert (Heps' : 0 < eps / Rabs h0) by (apply Rdiv_lt_0_compat; assumption).
    destruct (pow_lt_1_zero (1 - g) Habs (eps / Rabs h0) Heps') as [N HN].
    exists N. intros k Hk.
    specialize (HN k Hk).
    unfold R_dist in *.
    rewrite Rminus_0_r in *.
    rewrite Rabs_mult.
    apply Rmult_lt_compat_r with (r := Rabs h0) in HN; [| exact Hpos].
    replace (eps / Rabs h0 * Rabs h0) with eps in HN by (field; lra).
    exact HN.
Qed.

Fixpoint stamp_chain_age (xs : list nat) : nat :=
  match xs with
  | nil => 0%nat
  | x :: tl => (x + stamp_chain_age tl)%nat
  end.

Theorem stamp_chain_age_monotone (xs ys : list nat) :
    (stamp_chain_age xs <= stamp_chain_age (xs ++ ys))%nat.
Proof.
  induction xs as [| x tl IH]; simpl; lia.
Qed.
