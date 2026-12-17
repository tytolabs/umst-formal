(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ======================================================================== *)
(*  UMSTFormal.AdaptiveLoopLaws (ADAPTIVE-LOOP-LAWS)                        *)
(*  Twin of Lean/AdaptiveLoopLaws.lean. Zero Axiom, Parameter or Admitted.  *)
(* ======================================================================== *)

From Stdlib Require Import QArith Lqa.
Require Import UMSTFormal.UnfoldOpenSystemCategory.
Open Scope Q_scope.

Fixpoint q_pow_al (x : Q) (n : nat) : Q :=
  match n with
  | O => 1
  | S k => x * q_pow_al x k
  end.

Lemma q_pow_al_bounds (rho : Q) (n : nat) (h0 : 0 <= rho) (h1 : rho <= 1) :
    0 <= q_pow_al rho n /\ q_pow_al rho n <= 1.
Proof.
  induction n as [| k [IH0 IH1]]; simpl; [lra |].
  split.
  - apply Qmult_le_0_compat; assumption.
  - apply Qle_trans with (1 * q_pow_al rho k).
    + apply Qmult_le_compat_r; assumption.
    + lra.
Qed.

Theorem adaptive_loop_second_law (st : OpenStep)
    (hAdm : step_admissible st) (hClosed : step_supply st <= 0) :
    step_v1 st <= step_v0 st.
Proof.
  unfold step_admissible in hAdm. lra.
Qed.

Theorem adaptive_gain_bounded (rho e0 e1 : Q)
    (hRho0 : 0 <= rho) (hRho1 : rho <= 1) (he0 : 0 <= e0)
    (hBound : e1 <= rho * e0) :
    e1 <= e0.
Proof.
  assert (H : rho * e0 <= 1 * e0) by (apply Qmult_le_compat_r; assumption).
  lra.
Qed.

Theorem adaptive_contraction_n_steps (rho e0 : Q) (n : nat)
    (hRho0 : 0 <= rho) (hRho1 : rho <= 1) (he0 : 0 <= e0) :
    0 <= q_pow_al rho n * e0 /\ q_pow_al rho n * e0 <= e0.
Proof.
  destruct (q_pow_al_bounds rho n hRho0 hRho1) as [Hp0 Hp1].
  split.
  - apply Qmult_le_0_compat; assumption.
  - assert (H : q_pow_al rho n * e0 <= 1 * e0) by (apply Qmult_le_compat_r; assumption).
    lra.
Qed.
