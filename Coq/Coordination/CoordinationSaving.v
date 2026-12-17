(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import QArith Lqa.
Open Scope Q_scope.

Theorem glued_erasure_saves_mi (kBT hA hB iAB : Q) (hK : 0 <= kBT) (hI : 0 <= iAB) :
    kBT * (hA + hB - iAB) <= kBT * (hA + hB).
Proof.
  assert (Hd : 0 <= kBT * iAB) by (apply Qmult_le_0_compat; assumption).
  assert (Heq : kBT * (hA + hB - iAB) == kBT * (hA + hB) - kBT * iAB) by ring.
  lra.
Qed.

Theorem mi_bits_allowance_nonneg (kBT ln2 iBits : Q)
    (hK : 0 <= kBT) (hL : 0 <= ln2) (hI : 0 <= iBits) :
    0 <= kBT * ln2 * iBits.
Proof.
  apply Qmult_le_0_compat; [apply Qmult_le_0_compat; assumption | assumption].
Qed.

Theorem calibration_humility_nonneg (pHat pEmp : Q) :
    0 <= (pHat - pEmp) * (pHat - pEmp).
Proof.
  destruct (Qlt_le_dec (pHat - pEmp) 0).
  - assert (H : 0 <= (- (pHat - pEmp)) * (- (pHat - pEmp))) by (apply Qmult_le_0_compat; lra).
    assert (Heq : (- (pHat - pEmp)) * (- (pHat - pEmp)) == (pHat - pEmp) * (pHat - pEmp)) by ring.
    lra.
  - apply Qmult_le_0_compat; assumption.
Qed.
