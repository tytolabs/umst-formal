-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# GENERIC Pair (FORMAL-GENERIC-PAIR-CONSERVING-HALF)

Four-language formalization of the GENERIC pair `(L, M)` over exact rationals `ℚ`:
1. `poisson_conserves_energy`: antisymmetric Poisson bracket `L` conserves energy (`dE · (L · dE) = 0`)
2. `friction_entropy_nondecreasing`: PSD friction operator `M` yields non-decreasing entropy (`0 ≤ dS · (M · dS)`)
3. `degeneracy_energy_conserved`: `M · dE = 0` and `dE · (L · dE) = 0` give `dE/dt = 0`
4. `degeneracy_entropy_monotone`: `L · dS = 0` and `0 ≤ dS · (M · dS)` give `0 ≤ dS/dt`
5. `free_energy_lyapunov`: `dE/dt = 0`, `0 ≤ T`, `0 ≤ dS/dt` give `dF/dt = dE/dt - T * dS/dt ≤ 0`
-/

namespace UMST.GenericPair

/-- 1. `generic_pair.poisson_conserves_energy`:
    For any 2D antisymmetric Poisson operator `[[0, l], [-l, 0]]`, the energy rate
    `e1 * (l * e2) + e2 * (-l * e1)` vanishes identically. -/
theorem poisson_conserves_energy (l e1 e2 : ℚ) :
    e1 * (l * e2) + e2 * (-l * e1) = 0 := by
  ring

/-- 2. `generic_pair.friction_entropy_nondecreasing`:
    For any PSD diagonal/symmetric friction operator with `m1 ≥ 0, m2 ≥ 0`,
    `m1 * s1^2 + m2 * s2^2 ≥ 0`. -/
theorem friction_entropy_nondecreasing
    (m1 m2 s1 s2 : ℚ)
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) :
    0 ≤ m1 * (s1 * s1) + m2 * (s2 * s2) := by
  have h1 : 0 ≤ m1 * (s1 * s1) := mul_nonneg hm1 (mul_self_nonneg s1)
  have h2 : 0 ≤ m2 * (s2 * s2) := mul_nonneg hm2 (mul_self_nonneg s2)
  linarith

/-- 3. `generic_pair.degeneracy_energy_conserved`:
    Under GENERIC degeneracy (`eDotL = 0`, `eDotM = 0`), total energy rate `eDotL + eDotM = 0`. -/
theorem degeneracy_energy_conserved
    (eDotL eDotM : ℚ)
    (hL : eDotL = 0) (hM : eDotM = 0) :
    eDotL + eDotM = 0 := by
  linarith

/-- 4. `generic_pair.degeneracy_entropy_monotone`:
    Under GENERIC degeneracy (`sDotL = 0`, `0 ≤ sDotM`), total entropy rate `0 ≤ sDotL + sDotM`. -/
theorem degeneracy_entropy_monotone
    (sDotL sDotM : ℚ)
    (hL : sDotL = 0) (hM : 0 ≤ sDotM) :
    0 ≤ sDotL + sDotM := by
  linarith

/-- 5. `generic_pair.free_energy_lyapunov`:
    When energy is conserved (`eDot = 0`), temperature `0 ≤ T`, and entropy production `0 ≤ sDot`,
    the Helmholtz free energy is non-increasing: `eDot - T * sDot ≤ 0`. -/
theorem free_energy_lyapunov
    (eDot temp sDot : ℚ)
    (hE : eDot = 0) (hT : 0 ≤ temp) (hS : 0 ≤ sDot) :
    eDot - temp * sDot ≤ 0 := by
  have hTS : 0 ≤ temp * sDot := mul_nonneg hT hS
  linarith

end UMST.GenericPair
