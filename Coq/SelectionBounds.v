(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ======================================================================== *)
(*  UMSTFormal.SelectionBounds (SEL-L3-BOUNDS-LEAN) — twin of               *)
(*  Lean/SelectionBounds.lean. Voigt-Reuss, Hashin-Shtrikman, Mori-Tanaka   *)
(*  effective bulk modulus bounds composed with HomogenisationBounds, plus  *)
(*  the exact division-free Ashby performance-index ordering lemma.         *)
(*                                                                          *)
(*  Zero Axiom, Parameter or Admitted.                                      *)
(* ======================================================================== *)

From Stdlib Require Import QArith Lqa.
Require Import UMSTFormal.HomogenisationBounds.
Open Scope Q_scope.

Theorem voigt_reuss_bracket (f1 f2 E1 E2 : Q)
    (hf1 : 0 <= f1) (hf2 : 0 <= f2) (hsum : f1 + f2 == 1)
    (hE1 : 0 < E1) (hE2 : 0 < E2) :
    reuss_mean f1 f2 E1 E2 <= voigt_mean f1 f2 E1 E2.
Proof.
  exact (reuss_le_voigt f1 f2 E1 E2 hf1 hf2 hsum hE1 hE2).
Qed.

Definition hs_effective (f1 f2 K1 K2 alpha : Q) : Q :=
  (f1 * K1 * (alpha + 3 * K2) + f2 * K2 * (alpha + 3 * K1)) /
    (alpha + 3 * (f1 * K2 + f2 * K1)).

Definition hs_lower (f1 f2 K1 K2 G1 : Q) : Q :=
  hs_effective f1 f2 K1 K2 (3 * K1 + 4 * G1).

Definition hs_upper (f1 f2 K1 K2 G2 : Q) : Q :=
  hs_effective f1 f2 K1 K2 (3 * K2 + 4 * G2).

Definition mori_tanaka_bulk (f1 f2 K1 K2 G1 : Q) : Q :=
  hs_lower f1 f2 K1 K2 G1.

Lemma hs_denom_pos (f1 f2 K1 K2 alpha : Q)
    (hf1 : 0 <= f1) (hf2 : 0 <= f2) (hsum : f1 + f2 == 1)
    (hK1 : 0 < K1) (hK2 : 0 < K2) (halpha : 0 <= alpha) :
    0 < alpha + 3 * (f1 * K2 + f2 * K1).
Proof.
  pose proof (reuss_denom_pos f1 f2 K1 K2 hf1 hf2 hsum hK1 hK2) as Hr.
  unfold reuss_denom in Hr. lra.
Qed.

Lemma q_div_le_iff (a b c d : Q) (hb : 0 < b) (hd : 0 < d) :
    a / b <= c / d <-> a * d <= c * b.
Proof.
  assert (Hinv : 0 < / (b * d)).
  { apply Qinv_lt_0_compat. apply Qmult_lt_0_compat; assumption. }
  assert (Hbd : 0 < b * d) by (apply Qmult_lt_0_compat; assumption).
  split; intro H.
  - assert (H1 : (a / b) * (b * d) <= (c / d) * (b * d)).
    { apply Qmult_le_compat_r; [exact H | lra]. }
    assert (Hl : (a / b) * (b * d) == a * d) by (field; lra).
    assert (Hr : (c / d) * (b * d) == c * b) by (field; lra).
    lra.
  - assert (H1 : (a * d) * (/ (b * d)) <= (c * b) * (/ (b * d))).
    { apply Qmult_le_compat_r; [exact H | lra]. }
    assert (Hl : (a * d) * (/ (b * d)) == a / b) by (field; lra).
    assert (Hr : (c * b) * (/ (b * d)) == c / d) by (field; lra).
    lra.
Qed.

Lemma hs_effective_mono (f1 f2 K1 K2 a1 a2 : Q)
    (hf1 : 0 <= f1) (hf2 : 0 <= f2) (hsum : f1 + f2 == 1)
    (hK1 : 0 < K1) (hK2 : 0 < K2) (ha1 : 0 <= a1) (ha12 : a1 <= a2) :
    hs_effective f1 f2 K1 K2 a1 <= hs_effective f1 f2 K1 K2 a2.
Proof.
  unfold hs_effective.
  pose proof (hs_denom_pos f1 f2 K1 K2 a1 hf1 hf2 hsum hK1 hK2 ha1) as Hd1.
  pose proof (hs_denom_pos f1 f2 K1 K2 a2 hf1 hf2 hsum hK1 hK2 ltac:(lra)) as Hd2.
  apply (q_div_le_iff _ _ _ _ Hd1 Hd2).
  assert (Hgap :
    (f1 * K1 * (a2 + 3 * K2) + f2 * K2 * (a2 + 3 * K1)) * (a1 + 3 * (f1 * K2 + f2 * K1)) -
    (f1 * K1 * (a1 + 3 * K2) + f2 * K2 * (a1 + 3 * K1)) * (a2 + 3 * (f1 * K2 + f2 * K1)) ==
    3 * f1 * f2 * ((K2 - K1) * (K2 - K1)) * (a2 - a1)).
  { assert (Hf2 : f2 == 1 - f1) by lra. rewrite Hf2. ring. }
  assert (Hnn : 0 <= 3 * f1 * f2 * ((K2 - K1) * (K2 - K1)) * (a2 - a1)).
  { apply Qmult_le_0_compat; [| lra].
    apply Qmult_le_0_compat; [| apply sq_nonneg_q].
    apply Qmult_le_0_compat; [| exact hf2].
    lra. }
  lra.
Qed.

Lemma hs_effective_zero_eq_reuss (f1 f2 K1 K2 : Q)
    (hf1 : 0 <= f1) (hf2 : 0 <= f2) (hsum : f1 + f2 == 1)
    (hK1 : 0 < K1) (hK2 : 0 < K2) :
    hs_effective f1 f2 K1 K2 0 == reuss_mean f1 f2 K1 K2.
Proof.
  pose proof (reuss_denom_pos f1 f2 K1 K2 hf1 hf2 hsum hK1 hK2) as Hr.
  unfold hs_effective, reuss_mean, reuss_denom in *.
  assert (Hf2 : f2 == 1 - f1) by lra.
  assert (Hnz : ~ (f1 * K2 + f2 * K1 == 0)) by lra.
  assert (H3nz : ~ (0 + 3 * (f1 * K2 + f2 * K1) == 0)) by lra.
  assert (Hnum : f1 * K1 * (0 + 3 * K2) + f2 * K2 * (0 + 3 * K1) == 3 * (K1 * K2)).
  { rewrite Hf2. ring. }
  rewrite Hnum.
  field; lra.
Qed.

Lemma hs_effective_le_voigt (f1 f2 K1 K2 alpha : Q)
    (hf1 : 0 <= f1) (hf2 : 0 <= f2) (hsum : f1 + f2 == 1)
    (hK1 : 0 < K1) (hK2 : 0 < K2) (halpha : 0 <= alpha) :
    hs_effective f1 f2 K1 K2 alpha <= voigt_mean f1 f2 K1 K2.
Proof.
  pose proof (hs_denom_pos f1 f2 K1 K2 alpha hf1 hf2 hsum hK1 hK2 halpha) as Hd.
  unfold hs_effective, voigt_mean.
  assert (Hone : 0 < 1) by lra.
  assert (Hv : f1 * K1 + f2 * K2 == (f1 * K1 + f2 * K2) / 1) by (field).
  rewrite Hv.
  apply (q_div_le_iff _ _ _ _ Hd Hone).
  assert (Hdiff :
    (f1 * K1 + f2 * K2) * (alpha + 3 * (f1 * K2 + f2 * K1)) -
    (f1 * K1 * (alpha + 3 * K2) + f2 * K2 * (alpha + 3 * K1)) * 1 ==
    3 * f1 * f2 * ((K2 - K1) * (K2 - K1))).
  { assert (Hf2 : f2 == 1 - f1) by lra. rewrite Hf2. ring. }
  assert (Hnn : 0 <= 3 * f1 * f2 * ((K2 - K1) * (K2 - K1))).
  { apply Qmult_le_0_compat; [| apply sq_nonneg_q].
    apply Qmult_le_0_compat; [| exact hf2].
    lra. }
  lra.
Qed.

Theorem hashin_shtrikman_within_voigt_reuss (f1 f2 K1 K2 G1 G2 : Q)
    (hf1 : 0 <= f1) (hf2 : 0 <= f2) (hsum : f1 + f2 == 1)
    (hK1 : 0 < K1) (hK12 : K1 <= K2) (hG1 : 0 < G1) (hG12 : G1 <= G2) :
    reuss_mean f1 f2 K1 K2 <= hs_lower f1 f2 K1 K2 G1 /\
    hs_lower f1 f2 K1 K2 G1 <= hs_upper f1 f2 K1 K2 G2 /\
    hs_upper f1 f2 K1 K2 G2 <= voigt_mean f1 f2 K1 K2.
Proof.
  assert (hK2 : 0 < K2) by lra.
  assert (ha1 : 0 <= 3 * K1 + 4 * G1) by lra.
  assert (ha2 : 0 <= 3 * K2 + 4 * G2) by lra.
  assert (ha12 : 3 * K1 + 4 * G1 <= 3 * K2 + 4 * G2) by lra.
  repeat split.
  - rewrite <- (hs_effective_zero_eq_reuss f1 f2 K1 K2 hf1 hf2 hsum hK1 hK2).
    exact (hs_effective_mono f1 f2 K1 K2 0 (3 * K1 + 4 * G1) hf1 hf2 hsum hK1 hK2 ltac:(lra) ha1).
  - exact (hs_effective_mono f1 f2 K1 K2 (3 * K1 + 4 * G1) (3 * K2 + 4 * G2) hf1 hf2 hsum hK1 hK2 ha1 ha12).
  - exact (hs_effective_le_voigt f1 f2 K1 K2 (3 * K2 + 4 * G2) hf1 hf2 hsum hK1 hK2 ha2).
Qed.

Theorem mori_tanaka_bounds (f1 f2 K1 K2 G1 G2 : Q)
    (hf1 : 0 <= f1) (hf2 : 0 <= f2) (hsum : f1 + f2 == 1)
    (hK1 : 0 < K1) (hK12 : K1 <= K2) (hG1 : 0 < G1) (hG12 : G1 <= G2) :
    mori_tanaka_bulk f1 f2 K1 K2 G1 == hs_lower f1 f2 K1 K2 G1 /\
    reuss_mean f1 f2 K1 K2 <= mori_tanaka_bulk f1 f2 K1 K2 G1 /\
    mori_tanaka_bulk f1 f2 K1 K2 G1 <= voigt_mean f1 f2 K1 K2.
Proof.
  destruct (hashin_shtrikman_within_voigt_reuss f1 f2 K1 K2 G1 G2 hf1 hf2 hsum hK1 hK12 hG1 hG12)
    as [H1 [H2 H3]].
  unfold mori_tanaka_bulk.
  repeat split; try reflexivity; lra.
Qed.

Fixpoint q_pow (x : Q) (p : nat) : Q :=
  match p with
  | O => 1
  | S k => x * q_pow x k
  end.

Lemma q_pow_pos (x : Q) (p : nat) (hx : 0 < x) : 0 < q_pow x p.
Proof.
  induction p as [| k IH]; simpl; [lra | apply Qmult_lt_0_compat; assumption].
Qed.

Lemma q_pow_mono (x y : Q) (p : nat) (hx : 0 <= x) (hxy : x <= y) :
    q_pow x p <= q_pow y p.
Proof.
  induction p as [| k IH]; simpl; [lra |].
  assert (Hxk : 0 <= q_pow x k).
  { clear IH. induction k as [| m IHm]; simpl; [lra | apply Qmult_le_0_compat; assumption]. }
  apply Qle_trans with (y * q_pow x k).
  - apply Qmult_le_compat_r; assumption.
  - assert (Hy : 0 <= y) by lra.
    rewrite (Qmult_comm y (q_pow x k)), (Qmult_comm y (q_pow y k)).
    apply Qmult_le_compat_r; assumption.
Qed.

Theorem ashby_exact_order (E1 E2 rho1 rho2 : Q) (p : nat)
    (hr1 : 0 < rho1) (hr2 : 0 < rho2) :
    (E1 / q_pow rho1 p <= E2 / q_pow rho2 p <-> E1 * q_pow rho2 p <= E2 * q_pow rho1 p) /\
    (0 <= E1 -> E1 <= E2 -> rho2 <= rho1 -> E1 / q_pow rho1 p <= E2 / q_pow rho2 p).
Proof.
  pose proof (q_pow_pos rho1 p hr1) as Hp1.
  pose proof (q_pow_pos rho2 p hr2) as Hp2.
  pose proof (q_div_le_iff E1 (q_pow rho1 p) E2 (q_pow rho2 p) Hp1 Hp2) as Hiff.
  split; [exact Hiff |].
  intros hE1 hE12 hr21.
  apply Hiff.
  pose proof (q_pow_mono rho2 rho1 p ltac:(lra) hr21) as Hpow.
  apply Qle_trans with (E1 * q_pow rho1 p).
  - rewrite (Qmult_comm E1 (q_pow rho2 p)), (Qmult_comm E1 (q_pow rho1 p)).
    apply Qmult_le_compat_r; assumption.
  - apply Qmult_le_compat_r; [exact hE12 | lra].
Qed.
