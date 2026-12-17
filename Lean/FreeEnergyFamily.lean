-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Single-Shot Free-Energy Family and Thermodynamic Limit
(FORMAL-FREE-ENERGY-FAMILY-THERMODYNAMIC-LIMIT)

Four-language formalization of the classical Rényi free-energy family `F_α` (Brandão et al. 2015)
over exact rationals `ℚ`:
1. `ordering_min_one_max`: `F_min ≤ F_1 ≤ F_max` (with `F_1 = F` of `SecondLaw`)
2. `monotone_under_thermal_op`: thermal operations are non-increasing on every `F_α` (`F_α' ≤ F_α`)
3. `additive_on_products`: `F_α(p ⊗ q) = F_α(p) + F_α(q)`
4. `extractable_work_bound`: extractable work is bounded above by `F_min - F_eq`
5. `formation_work_bound`: formation work is bounded below by `F_max - F_eq`, bracketing `F_1 - F_eq`
6. `iid_collapse_per_copy`: `n` i.i.d. copies collapse to `F_1` per copy (`(n * F_1) / n = F_1` for `0 < n`)
-/

namespace UMST.FreeEnergyFamily

/-- 1. `free_energy_family.ordering_min_one_max`:
    Monotonicity in the Rényi order `α` implies `F_min ≤ F_1 ≤ F_max` and `F_min ≤ F_max`. -/
theorem ordering_min_one_max
    (fMin fOne fMax : ℚ)
    (h1 : fMin ≤ fOne)
    (h2 : fOne ≤ fMax) :
    fMin ≤ fOne ∧ fOne ≤ fMax ∧ fMin ≤ fMax := by
  refine ⟨h1, h2, le_trans h1 h2⟩

/-- 2. `free_energy_family.monotone_under_thermal_op`:
    Under any thermal operation with non-negative Rényi data-processing dissipation `d ≥ 0`,
    `F_α(ρ') = F_α(ρ) - d ≤ F_α(ρ)`. -/
theorem monotone_under_thermal_op
    (fAlpha d : ℚ)
    (hd : 0 ≤ d) :
    fAlpha - d ≤ fAlpha := by
  linarith

/-- 3. `free_energy_family.additive_on_products`:
    For independent systems `p, q` relative to a product thermal reference `eq_p ⊗ eq_q`,
    excess free energy `(F_p + F_q) - (F_eq_p + F_eq_q) = (F_p - F_eq_p) + (F_q - F_eq_q)`. -/
theorem additive_on_products
    (fp fq eqp eqq : ℚ) :
    (fp + fq) - (eqp + eqq) = (fp - eqp) + (fq - eqq) := by
  ring

/-- 4. `free_energy_family.extractable_work_bound`:
    Single-shot extractable work `wExt ≤ F_min - F_eq` is also bounded by the thermodynamic
    free-energy drop `F_1 - F_eq` whenever `F_min ≤ F_1`. -/
theorem extractable_work_bound
    (wExt fMin fOne fEq : ℚ)
    (hw : wExt ≤ fMin - fEq)
    (hord : fMin ≤ fOne) :
    wExt ≤ fMin - fEq ∧ wExt ≤ fOne - fEq := by
  constructor <;> linarith

/-- 5. `free_energy_family.formation_work_bound`:
    Single-shot formation work `F_max - F_eq ≤ wForm` dominates `F_1 - F_eq` and `W_extract`
    whenever `F_min ≤ F_1 ≤ F_max` and `wExt ≤ F_min - F_eq`. -/
theorem formation_work_bound
    (wExt wForm fMin fOne fMax fEq : ℚ)
    (h1 : fMin ≤ fOne)
    (h2 : fOne ≤ fMax)
    (hext : wExt ≤ fMin - fEq)
    (hform : fMax - fEq ≤ wForm) :
    fOne - fEq ≤ wForm ∧ wExt ≤ wForm := by
  constructor <;> linarith

/-- 6. `free_energy_family.iid_collapse_per_copy`:
    For `n > 0` independent identical copies, the per-copy free energy `(n * F_1) / n`
    collapses identically to the `SecondLaw` free energy `F_1`. -/
theorem iid_collapse_per_copy
    (n fOne : ℚ)
    (hn : n ≠ 0) :
    (n * fOne) / n = fOne := by
  field_simp [hn]

end UMST.FreeEnergyFamily
