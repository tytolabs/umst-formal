(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(**
  HomogenisationBounds (FORMAL-HOMOGENISATION-HILL-BOUNDS):
  Exact rational Coq twin of Lean/HomogenisationBounds.lean,
  Agda/HomogenisationBounds.agda, and Haskell/HomogenisationBounds.hs.
    1. `reuss_le_voigt`
    2. `hill_bounds_bracket`
    3. `hill_effective_passive_secondLaw`
*)

From Stdlib Require Import QArith Lqa.
Require Import UMSTFormal.Compat.Gate UMSTFormal.Process UMSTFormal.Convex.PassiveRoute.

Open Scope Q_scope.

Definition voigt_mean (f1 f2 E1 E2 : Q) : Q := f1 * E1 + f2 * E2.
Definition reuss_denom (f1 f2 E1 E2 : Q) : Q := f1 * E2 + f2 * E1.
Definition reuss_mean (f1 f2 E1 E2 : Q) : Q := (E1 * E2) / reuss_denom f1 f2 E1 E2.

Lemma reuss_denom_pos (f1 f2 E1 E2 : Q) :
  0 <= f1 -> 0 <= f2 -> f1 + f2 == 1 -> 0 < E1 -> 0 < E2 ->
  0 < reuss_denom f1 f2 E1 E2.
Proof.
  intros Hf1 Hf2 Hsum HE1 HE2.
  unfold reuss_denom.
  destruct (Qlt_le_dec 0 f1) as [Hf1p | Hf1z].
  - assert (H1 : 0 < f1 * E2) by (apply Qmult_lt_0_compat; assumption).
    assert (H2 : 0 <= f2 * E1) by (apply Qmult_le_0_compat; lra).
    lra.
  - assert (Hf2p : 0 < f2) by lra.
    assert (H1 : 0 <= f1 * E2) by (apply Qmult_le_0_compat; lra).
    assert (H2 : 0 < f2 * E1) by (apply Qmult_lt_0_compat; assumption).
    lra.
Qed.

Lemma reuss_mean_pos (f1 f2 E1 E2 : Q) :
  0 <= f1 -> 0 <= f2 -> f1 + f2 == 1 -> 0 < E1 -> 0 < E2 ->
  0 < reuss_mean f1 f2 E1 E2.
Proof.
  intros Hf1 Hf2 Hsum HE1 HE2.
  unfold reuss_mean, Qdiv.
  apply Qmult_lt_0_compat.
  - apply Qmult_lt_0_compat; assumption.
  - apply Qinv_lt_0_compat. exact (reuss_denom_pos f1 f2 E1 E2 Hf1 Hf2 Hsum HE1 HE2).
Qed.

Lemma sq_nonneg_q (x : Q) : 0 <= x * x.
Proof.
  destruct (Qlt_le_dec x 0) as [Hn | Hp].
  - assert (H : 0 <= (-x) * (-x)) by (apply Qmult_le_0_compat; lra). lra.
  - apply Qmult_le_0_compat; assumption.
Qed.

Lemma voigt_reuss_gap_identity (f1 f2 E1 E2 : Q) :
  f1 + f2 == 1 ->
  voigt_mean f1 f2 E1 E2 * reuss_denom f1 f2 E1 E2 - E1 * E2 ==
  f1 * f2 * ((E1 - E2) * (E1 - E2)).
Proof.
  intros Hsum. unfold voigt_mean, reuss_denom.
  assert (Hf2 : f2 == 1 - f1) by lra.
  rewrite Hf2. ring.
Qed.

(** 1. `homogenisation.reuss_le_voigt` *)
Theorem reuss_le_voigt (f1 f2 E1 E2 : Q) :
  0 <= f1 -> 0 <= f2 -> f1 + f2 == 1 -> 0 < E1 -> 0 < E2 ->
  reuss_mean f1 f2 E1 E2 <= voigt_mean f1 f2 E1 E2.
Proof.
  intros Hf1 Hf2 Hsum HE1 HE2.
  pose proof (reuss_denom_pos f1 f2 E1 E2 Hf1 Hf2 Hsum HE1 HE2) as Hden.
  pose proof (voigt_reuss_gap_identity f1 f2 E1 E2 Hsum) as Hgap.
  assert (Hnn : 0 <= f1 * f2 * ((E1 - E2) * (E1 - E2))).
  { apply Qmult_le_0_compat; [apply Qmult_le_0_compat; assumption | apply sq_nonneg_q]. }
  assert (Hmul : E1 * E2 <= voigt_mean f1 f2 E1 E2 * reuss_denom f1 f2 E1 E2) by lra.
  unfold reuss_mean, Qdiv.
  assert (Hinv : 0 <= / reuss_denom f1 f2 E1 E2)
    by (apply Qlt_le_weak; apply Qinv_lt_0_compat; exact Hden).
  assert (Hstep : (E1 * E2) * / reuss_denom f1 f2 E1 E2 <=
                  (voigt_mean f1 f2 E1 E2 * reuss_denom f1 f2 E1 E2) * / reuss_denom f1 f2 E1 E2)
    by (apply Qmult_le_compat_r; assumption).
  assert (Hsimp : (voigt_mean f1 f2 E1 E2 * reuss_denom f1 f2 E1 E2) * / reuss_denom f1 f2 E1 E2 ==
                  voigt_mean f1 f2 E1 E2) by (field; lra).
  lra.
Qed.

(** 2. `homogenisation.hill_bounds_bracket` *)
Theorem hill_bounds_bracket (f1 f2 E1 E2 E_eff : Q) :
  0 <= f1 -> 0 <= f2 -> f1 + f2 == 1 -> 0 < E1 -> 0 < E2 ->
  reuss_mean f1 f2 E1 E2 <= E_eff ->
  E_eff <= voigt_mean f1 f2 E1 E2 ->
  0 < E_eff /\
  reuss_mean f1 f2 E1 E2 <= E_eff /\
  E_eff <= voigt_mean f1 f2 E1 E2 /\
  reuss_mean f1 f2 E1 E2 <= voigt_mean f1 f2 E1 E2.
Proof.
  intros Hf1 Hf2 Hsum HE1 HE2 Hlo Hhi.
  pose proof (reuss_mean_pos f1 f2 E1 E2 Hf1 Hf2 Hsum HE1 HE2) as Hrp.
  pose proof (reuss_le_voigt f1 f2 E1 E2 Hf1 Hf2 Hsum HE1 HE2) as Hrv.
  repeat split; lra.
Qed.

(** 3. `homogenisation.hill_effective_passive_secondLaw` *)
Theorem hill_effective_passive_secondLaw (f1 f2 E1 E2 E_eff D : Q)
  (old new_ : ThermodynamicState) :
  0 <= f1 -> 0 <= f2 -> f1 + f2 == 1 -> 0 < E1 -> 0 < E2 ->
  reuss_mean f1 f2 E1 E2 <= E_eff ->
  E_eff <= voigt_mean f1 f2 E1 E2 ->
  0 <= D ->
  density new_ - density old <= delta_mass ->
  density old - density new_ <= delta_mass ->
  (free_energy new_ - free_energy old) + D <= 0 ->
  0 < E_eff /\ SecondLaw transition (thermodynamic old new_).
Proof.
  intros Hf1 Hf2 Hsum HE1 HE2 Hlo Hhi HD Hm1 Hm2 Hbal.
  split.
  - exact (proj1 (hill_bounds_bracket f1 f2 E1 E2 E_eff Hf1 Hf2 Hsum HE1 HE2 Hlo Hhi)).
  - exact (passive_inequality_secondLaw D old new_ Hm1 Hm2 HD Hbal).
Qed.
