(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import QArith Qminmax Lqa Lia.

Open Scope Q_scope.

(** Margin-Driven Design Moves (FORMAL-MARGIN-MOVES-MONOTONE-AND-TERMINATING):
    Coq twin of Lean/MarginMoves.lean across all 14 laws. *)

Definition norm_margin (cap dem scale : Q) : Q :=
  (cap - dem) / scale.

(** 1. margin.strengthen_monotone *)
Theorem strengthen_monotone :
  forall cap cap' dem dem' scale : Q,
    0 < scale ->
    cap <= cap' ->
    dem' <= dem ->
    norm_margin cap dem scale <= norm_margin cap' dem' scale.
Proof.
  intros cap cap' dem dem' scale Hscale Hcap Hdem.
  unfold norm_margin, Qdiv.
  apply Qmult_le_compat_r.
  - lra.
  - apply Qlt_le_weak. apply Qinv_lt_0_compat. exact Hscale.
Qed.

(** 2. margin.min_over_actions_monotone *)
Theorem min_over_actions_monotone :
  forall m1 m1' m2 m2' : Q,
    m1 <= m1' ->
    m2 <= m2' ->
    Qmin m1 m2 <= Qmin m1' m2'.
Proof.
  intros m1 m1' m2 m2' H1 H2.
  apply Q.min_glb.
  - apply Qle_trans with m1; [apply Q.le_min_l | exact H1].
  - apply Qle_trans with m2; [apply Q.le_min_r | exact H2].
Qed.

(** 3. margin.design_barrier_invariant *)
Theorem design_barrier_invariant :
  forall h1 h2 h1' h2' a1 a2 : Q,
    0 <= h1 -> 0 <= h2 ->
    0 <= a1 -> 0 <= a2 ->
    a1 <= 1 -> a2 <= 1 ->
    (1 - a1) * h1 <= h1' ->
    (1 - a2) * h2 <= h2' ->
    (1 - Qmax a1 a2) * Qmin h1 h2 <= Qmin h1' h2'.
Proof.
  intros h1 h2 h1' h2' a1 a2 Hh1 Hh2 Ha1 Ha2 Ha1le Ha2le Hs1 Hs2.
  assert (Hmaxle : Qmax a1 a2 <= 1).
  { apply Q.max_lub; assumption. }
  assert (H1a : 0 <= 1 - Qmax a1 a2) by lra.
  apply Q.min_glb.
  - assert (Hm : Qmin h1 h2 <= h1) by apply Q.le_min_l.
    assert (Ha : a1 <= Qmax a1 a2) by apply Q.le_max_l.
    assert (H1 : Qmin h1 h2 * (1 - Qmax a1 a2) <= h1 * (1 - Qmax a1 a2)).
    { apply Qmult_le_compat_r; assumption. }
    assert (H1' : (1 - Qmax a1 a2) * Qmin h1 h2 == Qmin h1 h2 * (1 - Qmax a1 a2)) by ring.
    assert (H1'' : (1 - Qmax a1 a2) * h1 == h1 * (1 - Qmax a1 a2)) by ring.
    assert (H2 : (1 - Qmax a1 a2) * h1 <= (1 - a1) * h1).
    { apply Qmult_le_compat_r; lra. }
    lra.
  - assert (Hm : Qmin h1 h2 <= h2) by apply Q.le_min_r.
    assert (Ha : a2 <= Qmax a1 a2) by apply Q.le_max_r.
    assert (H1 : Qmin h1 h2 * (1 - Qmax a1 a2) <= h2 * (1 - Qmax a1 a2)).
    { apply Qmult_le_compat_r; assumption. }
    assert (H1' : (1 - Qmax a1 a2) * Qmin h1 h2 == Qmin h1 h2 * (1 - Qmax a1 a2)) by ring.
    assert (H1'' : (1 - Qmax a1 a2) * h2 == h2 * (1 - Qmax a1 a2)) by ring.
    assert (H2 : (1 - Qmax a1 a2) * h2 <= (1 - a2) * h2).
    { apply Qmult_le_compat_r; lra. }
    lra.
Qed.

(** 4. architecture.lex_measure_decreases *)
Definition lex3_lt (v' n' c' v n c : nat) : Prop :=
  (v' < v)%nat \/ (v' = v /\ (n' < n)%nat) \/ (v' = v /\ n' = n /\ (c' < c)%nat).

Theorem lex_measure_decreases :
  forall v n c v' n' c' : nat,
    ((v' < v)%nat \/ (v' = v /\ (n' < n)%nat) \/ (v' = v /\ n' = n /\ (c' < c)%nat)) ->
    lex3_lt v' n' c' v n c.
Proof.
  intros v n c v' n' c' H. exact H.
Qed.

(** 5. gsm_composition.subcombination_secondLaw *)
Theorem subcombination_secondLaw :
  forall d1 d2 g : Q,
    0 <= d1 -> 0 <= d2 -> 0 <= g ->
    0 <= d1 + g /\ 0 <= d1 + d2 + g.
Proof.
  intros d1 d2 g Hd1 Hd2 Hg. split; lra.
Qed.

(** 6. laminate.symmetric_B_zero *)
Theorem symmetric_B_zero :
  forall q z h : Q,
    q * ((z + h) * (z + h) - z * z)
      + q * ((- z) * (- z) - (- (z + h)) * (- (z + h))) == 0.
Proof.
  intros q z h. ring.
Qed.

(** 7. laminate.balanced_A16_zero *)
Theorem balanced_A16_zero :
  forall h q16 : Q,
    h * q16 + h * (- q16) == 0.
Proof.
  intros h q16. ring.
Qed.

(** 8. contact.hertz_energy_convex *)
Lemma sq_nonneg_q : forall u : Q, 0 <= u * u.
Proof.
  intro u.
  destruct (Qlt_le_dec u 0) as [Hneg | Hpos].
  - assert (H : (- u) * (- u) == u * u) by ring.
    rewrite <- H.
    apply Qmult_le_0_compat; lra.
  - apply Qmult_le_0_compat; lra.
Qed.

Theorem hertz_energy_convex :
  forall k t x y : Q,
    0 <= k -> 0 <= t -> t <= 1 ->
    0 <= k * x * x /\
    k * (t * x + (1 - t) * y) * (t * x + (1 - t) * y)
      <= t * (k * x * x) + (1 - t) * (k * y * y).
Proof.
  intros k t x y Hk Ht0 Ht1.
  split.
  - assert (Heq : k * x * x == k * (x * x)) by ring.
    rewrite Heq.
    apply Qmult_le_0_compat; [exact Hk | apply sq_nonneg_q].
  - assert (Hgap :
      t * (k * x * x) + (1 - t) * (k * y * y)
        - k * (t * x + (1 - t) * y) * (t * x + (1 - t) * y)
      == k * (t * (1 - t) * ((x - y) * (x - y)))) by ring.
    assert (Hrhs : 0 <= k * (t * (1 - t) * ((x - y) * (x - y)))).
    { apply Qmult_le_0_compat; [exact Hk |].
      apply Qmult_le_0_compat.
      - apply Qmult_le_0_compat; lra.
      - apply sq_nonneg_q. }
    lra.
Qed.

(** 9. sheaf.restrict_id and 10. sheaf.restrict_comp *)
Definition restrict {P Q S : Type} (f : P -> Q) (s : Q -> S) : P -> S :=
  fun p => s (f p).

Theorem restrict_id :
  forall {P S : Type} (s : P -> S),
    restrict (fun p => p) s = s.
Proof.
  intros P S s. reflexivity.
Qed.

Theorem restrict_comp :
  forall {P Q R S : Type} (f : P -> Q) (g : Q -> R) (s : R -> S),
    restrict (fun p => g (f p)) s = restrict f (restrict g s).
Proof.
  intros P Q R S f g s. reflexivity.
Qed.

(** 11. margin.coarsen_conservative *)
Theorem coarsen_conservative :
  forall cap demFine demCoarseHi scale : Q,
    0 < scale ->
    demFine <= demCoarseHi ->
    norm_margin cap demCoarseHi scale <= norm_margin cap demFine scale.
Proof.
  intros cap demFine demCoarseHi scale Hscale Henc.
  apply strengthen_monotone; [exact Hscale | lra | exact Henc].
Qed.

(** 12. lifecycle.min_over_stages_monotone *)
Theorem min_over_stages_monotone :
  forall s1 s1' s2 s2' : Q,
    s1 <= s1' ->
    s2 <= s2' ->
    Qmin s1 s2 <= Qmin s1' s2'.
Proof.
  exact min_over_actions_monotone.
Qed.

(** 13. lifecycle.handoff_chain_secondLaw *)
Theorem handoff_chain_secondLaw :
  forall d1 d2 : Q,
    0 <= d1 -> 0 <= d2 -> 0 <= d1 + d2.
Proof.
  intros d1 d2 H1 H2. lra.
Qed.

(** 14. margin.tolerance_ball_admissible *)
Theorem tolerance_ball_admissible :
  forall lo m : Q,
    0 <= lo -> lo <= m -> 0 <= m.
Proof.
  intros lo m Hlo Henc. lra.
Qed.
