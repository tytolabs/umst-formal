-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith

/-!
# SeparationCost (FORMAL-SEPARATION-COST-MIXING-ENTROPY)

Minimum thermodynamic work of separating an ideal mixture: `W_in ≥ T * ΔS_mix ≥ 0`.
-/

namespace UMST.SeparationCost

/-- **separation_cost.mixing_entropy_term_nonneg**:
    Each ideal mixing entropy summand `x * logInvX` is non-negative when `0 ≤ x` and `0 ≤ logInvX`. -/
theorem mixing_entropy_term_nonneg (x logInvX : ℚ) (hx : 0 ≤ x) (hLog : 0 ≤ logInvX) :
    0 ≤ x * logInvX :=
  mul_nonneg hx hLog

/-- **separation_cost.work_floor**:
    When `T ≥ 0`, `nR ≥ 0`, `dSmix ≥ 0`, any work input meeting the refinement floor
    `T * (nR * dSmix) ≤ wIn` is non-negative. -/
theorem separation_work_floor (temp nR dSmix wIn : ℚ)
    (hT : 0 ≤ temp) (hNR : 0 ≤ nR) (hS : 0 ≤ dSmix)
    (hFloor : temp * (nR * dSmix) ≤ wIn) :
    0 ≤ temp * (nR * dSmix) ∧ 0 ≤ wIn := by
  have h1 : 0 ≤ nR * dSmix := mul_nonneg hNR hS
  have h2 : 0 ≤ temp * (nR * dSmix) := mul_nonneg hT h1
  exact ⟨h2, le_trans h2 hFloor⟩

/-- **separation_cost.underfunded_refused**:
    Any separation attempt with `wIn < temp * dSmix` is refused. -/
theorem underfunded_separation_refused (temp dSmix wIn : ℚ) (hLt : wIn < temp * dSmix) :
    ¬ (temp * dSmix ≤ wIn) := by
  linarith

end UMST.SeparationCost
