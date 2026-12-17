-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# QuadraticDrag (FORMAL-FLIGHT-ENERGY-NONINCREASING)

A body in free flight under quadratic drag with `0 ≤ cD` loses mechanical energy
at rate `F_d * v = cD * v^3 ≥ 0` (`SecondLaw` passive step); `cD < 0` is refused.
-/

namespace UMST.QuadraticDrag

def dragPower (cD v : ℚ) : ℚ := cD * v * v * v

/-- **quadratic_drag.power_nonneg**:
    Mechanical energy dissipation rate `cD * v^3` is non-negative for `0 ≤ cD` and `0 ≤ v`. -/
theorem quadratic_drag_power_nonneg (cD v : ℚ) (hC : 0 ≤ cD) (hv : 0 ≤ v) :
    0 ≤ dragPower cD v := by
  unfold dragPower
  exact mul_nonneg (mul_nonneg (mul_nonneg hC hv) hv) hv

/-- **quadratic_drag.flight_energy_nonincreasing**:
    Under a passive free-flight step `E1 = E0 - dt * (cD * v^3)` with `0 ≤ cD`, `0 ≤ v`, `0 ≤ dt`,
    mechanical energy is non-increasing (`E1 ≤ E0`). -/
theorem flight_energy_nonincreasing (e0 dt cD v : ℚ)
    (hDt : 0 ≤ dt) (hC : 0 ≤ cD) (hv : 0 ≤ v) :
    e0 - dt * dragPower cD v ≤ e0 := by
  have hp : 0 ≤ dragPower cD v := quadratic_drag_power_nonneg cD v hC hv
  have hd : 0 ≤ dt * dragPower cD v := mul_nonneg hDt hp
  linarith

/-- **quadratic_drag.negative_drag_refused**:
    A negative drag coefficient `cD < 0` at positive speed `0 < v` produces negative
    dissipation `cD * v^3 < 0` and is refused. -/
theorem negative_drag_refused (cD v : ℚ) (hC : cD < 0) (hv : 0 < v) :
    dragPower cD v < 0 := by
  unfold dragPower
  have hv3 : 0 < v * (v * v) := mul_pos hv (mul_pos hv hv)
  have hNeg : cD * (v * (v * v)) < 0 := mul_neg_of_neg_of_pos hC hv3
  linarith [show cD * v * v * v = cD * (v * (v * v)) by ring]

end UMST.QuadraticDrag
