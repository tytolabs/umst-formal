-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith

/-!
# RefinementsImplySecondLaw (FORMAL-REFINEMENTS-IMPLY-SECONDLAW)

Critical guard against a second predicate: GENERIC degeneracy, `F_alpha` at `α = 1`,
and the housekeeping/excess split each imply the single `SecondLaw` inequality.
-/

namespace UMST.RefinementsImplySecondLaw

/-- **refinements_second_law.generic_degeneracy**:
    GENERIC energy conservation (`dE = 0`) and metric entropy production (`0 ≤ dS`) imply
    `dE - T * dS ≤ 0` for any `0 ≤ T`. -/
theorem generic_degeneracy_implies_second_law (dE dS temp : ℚ)
    (hE : dE = 0) (hS : 0 ≤ dS) (hT : 0 ≤ temp) :
    dE - temp * dS ≤ 0 := by
  have h1 : 0 ≤ temp * dS := mul_nonneg hT hS
  linarith

/-- **refinements_second_law.f_alpha_one**:
    At `alpha = 1`, `F_alpha = U - alpha * T * S` reduces to `U - T * S`, so `ΔF ≤ wIn`
    implies the single `SecondLaw` inequality. -/
theorem f_alpha_one_implies_second_law (u0 u1 s0 s1 temp wIn : ℚ)
    (hStep : (u1 - 1 * temp * s1) - (u0 - 1 * temp * s0) ≤ wIn) :
    (u1 - temp * s1) - (u0 - temp * s0) ≤ wIn := by
  linarith

/-- **refinements_second_law.housekeeping_excess**:
    Non-negative housekeeping `0 ≤ sHk` and excess `0 ≤ sEx` entropy production imply
    `0 ≤ sHk + sEx` and `dF ≤ wIn` when `dF = wIn - temp * (sHk + sEx)` with `0 ≤ temp`. -/
theorem housekeeping_excess_implies_second_law (sHk sEx temp wIn dF : ℚ)
    (hHk : 0 ≤ sHk) (hEx : 0 ≤ sEx) (hT : 0 ≤ temp)
    (hBal : dF = wIn - temp * (sHk + sEx)) :
    0 ≤ sHk + sEx ∧ dF ≤ wIn := by
  have hSum : 0 ≤ sHk + sEx := by linarith
  have hDiss : 0 ≤ temp * (sHk + sEx) := mul_nonneg hT hSum
  exact ⟨hSum, by linarith⟩

end UMST.RefinementsImplySecondLaw
