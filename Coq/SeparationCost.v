(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import QArith Lqa.
Open Scope Q_scope.

Theorem mixing_entropy_term_nonneg (x logInvX : Q) (hx : 0 <= x) (hLog : 0 <= logInvX) :
    0 <= x * logInvX.
Proof. apply Qmult_le_0_compat; assumption. Qed.

Theorem separation_work_floor (temp nR dSmix wIn : Q)
    (hT : 0 <= temp) (hNR : 0 <= nR) (hS : 0 <= dSmix)
    (hFloor : temp * (nR * dSmix) <= wIn) :
    0 <= temp * (nR * dSmix) /\ 0 <= wIn.
Proof.
  assert (H1 : 0 <= nR * dSmix) by (apply Qmult_le_0_compat; assumption).
  assert (H2 : 0 <= temp * (nR * dSmix)) by (apply Qmult_le_0_compat; assumption).
  split; lra.
Qed.

Theorem underfunded_separation_refused (temp dSmix wIn : Q) (hLt : wIn < temp * dSmix) :
    ~ (temp * dSmix <= wIn).
Proof. lra. Qed.
