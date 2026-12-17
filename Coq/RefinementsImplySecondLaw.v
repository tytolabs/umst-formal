(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import QArith Lqa.
Open Scope Q_scope.

Theorem generic_degeneracy_implies_second_law (dE dS temp : Q)
    (hE : dE == 0) (hS : 0 <= dS) (hT : 0 <= temp) :
    dE - temp * dS <= 0.
Proof.
  assert (H1 : 0 <= temp * dS) by (apply Qmult_le_0_compat; assumption).
  lra.
Qed.

Theorem f_alpha_one_implies_second_law (u0 u1 s0 s1 temp wIn : Q)
    (hStep : (u1 - 1 * temp * s1) - (u0 - 1 * temp * s0) <= wIn) :
    (u1 - temp * s1) - (u0 - temp * s0) <= wIn.
Proof. lra. Qed.

Theorem housekeeping_excess_implies_second_law (sHk sEx temp wIn dF : Q)
    (hHk : 0 <= sHk) (hEx : 0 <= sEx) (hT : 0 <= temp)
    (hBal : dF == wIn - temp * (sHk + sEx)) :
    0 <= sHk + sEx /\ dF <= wIn.
Proof.
  assert (Hsum : 0 <= sHk + sEx) by lra.
  assert (Hdiss : 0 <= temp * (sHk + sEx)) by (apply Qmult_le_0_compat; assumption).
  split; lra.
Qed.
