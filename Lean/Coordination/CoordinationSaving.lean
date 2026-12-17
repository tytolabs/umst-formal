-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coordination.CoordinationSaving (FORMAL-COORDINATION-SAVING)

Erasing the glued agent's record costs `I(A:B)` less than erasing the two records apart;
`k_B * T * ln2 * I_bits ≥ 0`; calibration error `(pHat - pEmp)^2 ≥ 0`.
-/

namespace UMST.Coordination.CoordinationSaving

/-- **coordination_saving.glued_erasure_saves_mi**:
    For `0 ≤ kBT` and `0 ≤ iAB`, erasing the glued record costs no more than erasing apart:
    `kBT * (hA + hB - iAB) ≤ kBT * (hA + hB)`. -/
theorem glued_erasure_saves_mi (kBT hA hB iAB : ℚ) (hK : 0 ≤ kBT) (hI : 0 ≤ iAB) :
    kBT * (hA + hB - iAB) ≤ kBT * (hA + hB) := by
  have hDiff : 0 ≤ kBT * iAB := mul_nonneg hK hI
  linarith [show kBT * (hA + hB - iAB) = kBT * (hA + hB) - kBT * iAB by ring]

/-- **coordination_saving.mi_bits_allowance_nonneg**:
    The `measureFeedback` allowance `kBT * ln2 * iBits` is non-negative for non-negative inputs. -/
theorem mi_bits_allowance_nonneg (kBT ln2 iBits : ℚ)
    (hK : 0 ≤ kBT) (hL : 0 ≤ ln2) (hI : 0 ≤ iBits) :
    0 ≤ kBT * ln2 * iBits :=
  mul_nonneg (mul_nonneg hK hL) hI

/-- **coordination_saving.calibration_humility_nonneg**:
    Squared calibration error `(pHat - pEmp) * (pHat - pEmp)` is non-negative. -/
theorem calibration_humility_nonneg (pHat pEmp : ℚ) :
    0 ≤ (pHat - pEmp) * (pHat - pEmp) :=
  mul_self_nonneg (pHat - pEmp)

end UMST.Coordination.CoordinationSaving
