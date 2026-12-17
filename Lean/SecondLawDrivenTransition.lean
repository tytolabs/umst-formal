-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith

/-!
# SecondLawDrivenTransition (FORMAL-SECONDLAW-DRIVEN-TRANSITION)

A driven transition step is a case of the single `SecondLaw` inequality
`ΔF ≤ W_in + k_B * T * I` rather than a second predicate.
-/

namespace UMST.SecondLawDrivenTransition

/-- **second_law_driven.admissible_iff**:
    A driven transition satisfies `dF ≤ wIn + kBTI` iff its residual `dF - wIn - kBTI ≤ 0`. -/
theorem driven_step_admissible (dF wIn kBTI : ℚ) :
    dF ≤ wIn + kBTI ↔ dF - wIn - kBTI ≤ 0 := by
  constructor <;> intro h <;> linarith

/-- **second_law_driven.passive_specialization**:
    When work input `wIn = 0` and information allowance `kBTI = 0`, driven admissibility
    specializes directly to passive `dF ≤ 0`. -/
theorem driven_step_passive_specialization (dF : ℚ) (h : dF ≤ 0 + 0) :
    dF ≤ 0 := by
  linarith

/-- **second_law_driven.violation_refused**:
    Any driven step with `wIn + kBTI < dF` is refused by the single `SecondLaw` predicate. -/
theorem driven_step_violation_refused (dF wIn kBTI : ℚ) (hViol : wIn + kBTI < dF) :
    ¬ (dF ≤ wIn + kBTI) := by
  linarith

end UMST.SecondLawDrivenTransition
