-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith

/-!
# DevelopmentLyapunov (FORMAL-DEVELOPMENT-LYAPUNOV)

Exact rational Lyapunov potential for development state:
`V = wD * openDefects + unverifiedCloses + excessHeldClaims`.
-/

namespace UMST.DevelopmentLyapunov

def devV (wD d u h : ℚ) : ℚ := wD * d + u + h

/-- **dev_lyapunov.nonneg**:
    For non-negative weights and counts, the development Lyapunov potential is non-negative. -/
theorem dev_lyapunov_nonneg (wD d u h : ℚ)
    (hw : 0 ≤ wD) (hd : 0 ≤ d) (hu : 0 ≤ u) (hh : 0 ≤ h) :
    0 ≤ devV wD d u h := by
  unfold devV
  have h1 : 0 ≤ wD * d := mul_nonneg hw hd
  linarith

/-- **dev_lyapunov.step_nonincreasing**:
    Every admitted learn-cycle step (`d1 ≤ d0`, `u1 ≤ u0`, `h1 ≤ h0`, `wD ≥ 0`) does not
    increase the development Lyapunov potential `V`. -/
theorem dev_lyapunov_step_nonincreasing (wD d0 d1 u0 u1 h0 h1 : ℚ)
    (hw : 0 ≤ wD) (hd : d1 ≤ d0) (hu : u1 ≤ u0) (hh : h1 ≤ h0) :
    devV wD d1 u1 h1 ≤ devV wD d0 u0 h0 := by
  unfold devV
  have hm : wD * d1 ≤ wD * d0 := mul_le_mul_of_nonneg_left hd hw
  linarith

/-- **dev_lyapunov.regression_refused**:
    Any step with `V0 < V1` is refused as a Lyapunov regression. -/
theorem dev_lyapunov_regression_refused (v0 v1 : ℚ) (hLt : v0 < v1) :
    ¬ (v1 ≤ v0) := by
  linarith

end UMST.DevelopmentLyapunov
