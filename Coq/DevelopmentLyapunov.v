(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import QArith Lqa.
Open Scope Q_scope.

Definition dev_v (wD d u h : Q) : Q := wD * d + u + h.

Theorem dev_lyapunov_nonneg (wD d u h : Q)
    (hw : 0 <= wD) (hd : 0 <= d) (hu : 0 <= u) (hh : 0 <= h) :
    0 <= dev_v wD d u h.
Proof.
  unfold dev_v.
  assert (H1 : 0 <= wD * d) by (apply Qmult_le_0_compat; assumption).
  lra.
Qed.

Theorem dev_lyapunov_step_nonincreasing (wD d0 d1 u0 u1 h0 h1 : Q)
    (hw : 0 <= wD) (hd : d1 <= d0) (hu : u1 <= u0) (hh : h1 <= h0) :
    dev_v wD d1 u1 h1 <= dev_v wD d0 u0 h0.
Proof.
  unfold dev_v.
  assert (Hd01 : 0 <= wD * (d0 - d1)) by (apply Qmult_le_0_compat; lra).
  assert (Heq : wD * d0 - wD * d1 == wD * (d0 - d1)) by ring.
  lra.
Qed.

Theorem dev_lyapunov_regression_refused (v0 v1 : Q) (hLt : v0 < v1) :
    ~ (v1 <= v0).
Proof. lra. Qed.
