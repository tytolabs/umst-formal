-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
/-
  HomogenisationBounds (FORMAL-HOMOGENISATION-HILL-BOUNDS):
  For a mixture of linear elastic phases with volume fractions summing to one
  (`f₁, f₂ ≥ 0`, `f₁ + f₂ = 1`) and positive phase moduli (`E₁, E₂ > 0`):
    1. `reuss_le_voigt`: the Reuss (harmonic) mean `E_R = (E₁ * E₂) / (f₁ * E₂ + f₂ * E₁)`
       is always at most the Voigt (arithmetic) mean `E_V = f₁ * E₁ + f₂ * E₂`,
       via the exact algebraic gap `(f₁ E₁ + f₂ E₂)(f₁ E₂ + f₂ E₁) - E₁ E₂ = f₁ f₂ (E₁ - E₂)² ≥ 0`.
    2. `hill_bounds_bracket`: any effective stiffness `E_eff` satisfying the minimum
       complementary energy lower bound (`E_R ≤ E_eff`) and minimum potential energy
       upper bound (`E_eff ≤ E_V`) lies in `(0, E_V]` with `E_R ≤ E_eff ≤ E_V`
       (elastic instance of the scale functor preserving admissibility).
    3. `hill_effective_passive_secondLaw`: a passive step with effective elastic dissipation
       enters `UMST.Convex.PassiveRoute.passive_inequality_secondLaw` as `SecondLaw .transition`.

  Hashin–Shtrikman bounds remain a typed `Absent` until proved.
  Zero custom axioms.
-/

import Process
import Convex.PassiveRoute
import Mathlib.Tactic

open UMST.ProcessFamily UMST.Core UMST.Real UMST.Convex.PassiveRoute

namespace UMST.HomogenisationBounds

/-- Voigt (arithmetic) upper bound `E_V = f₁ E₁ + f₂ E₂`. -/
def voigtMean (f₁ f₂ E₁ E₂ : ℝ) : ℝ :=
  f₁ * E₁ + f₂ * E₂

/-- Reuss (harmonic) denominator `f₁ E₂ + f₂ E₁`. -/
def reussDenom (f₁ f₂ E₁ E₂ : ℝ) : ℝ :=
  f₁ * E₂ + f₂ * E₁

/-- Reuss (harmonic) lower bound `E_R = (E₁ E₂) / (f₁ E₂ + f₂ E₁)`. -/
noncomputable def reussMean (f₁ f₂ E₁ E₂ : ℝ) : ℝ :=
  (E₁ * E₂) / reussDenom f₁ f₂ E₁ E₂

/-- Positivity of the Reuss denominator for `f₁, f₂ ≥ 0`, `f₁ + f₂ = 1`, `E₁, E₂ > 0`. -/
theorem reussDenom_pos {f₁ f₂ E₁ E₂ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hsum : f₁ + f₂ = 1)
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) :
    0 < reussDenom f₁ f₂ E₁ E₂ := by
  unfold reussDenom
  have hmin : 0 < min E₁ E₂ := lt_min hE₁ hE₂
  have h1 : f₁ * min E₁ E₂ ≤ f₁ * E₂ := mul_le_mul_of_nonneg_left (min_le_right E₁ E₂) hf₁
  have h2 : f₂ * min E₁ E₂ ≤ f₂ * E₁ := mul_le_mul_of_nonneg_left (min_le_left E₁ E₂) hf₂
  have h3 : (f₁ + f₂) * min E₁ E₂ = min E₁ E₂ := by rw [hsum, one_mul]
  linarith

/-- Positivity of the Reuss lower bound. -/
theorem reussMean_pos {f₁ f₂ E₁ E₂ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hsum : f₁ + f₂ = 1)
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) :
    0 < reussMean f₁ f₂ E₁ E₂ :=
  div_pos (mul_pos hE₁ hE₂) (reussDenom_pos hf₁ hf₂ hsum hE₁ hE₂)

/-- Exact Voigt–Reuss algebraic gap identity when `f₁ + f₂ = 1`. -/
theorem voigt_reuss_gap_identity {f₁ f₂ E₁ E₂ : ℝ} (hsum : f₁ + f₂ = 1) :
    voigtMean f₁ f₂ E₁ E₂ * reussDenom f₁ f₂ E₁ E₂ - E₁ * E₂ =
    f₁ * f₂ * (E₁ - E₂) ^ 2 := by
  unfold voigtMean reussDenom
  have hf₂ : f₂ = 1 - f₁ := by linarith
  subst hf₂
  ring

/-- **1. `homogenisation.reuss_le_voigt`**: the Reuss (harmonic) mean is at most the
    Voigt (arithmetic) mean for every linear elastic mixture (`f₁ + f₂ = 1`). -/
theorem reuss_le_voigt {f₁ f₂ E₁ E₂ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hsum : f₁ + f₂ = 1)
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) :
    reussMean f₁ f₂ E₁ E₂ ≤ voigtMean f₁ f₂ E₁ E₂ := by
  unfold reussMean
  have hden : 0 < reussDenom f₁ f₂ E₁ E₂ := reussDenom_pos hf₁ hf₂ hsum hE₁ hE₂
  rw [div_le_iff₀ hden]
  have hgap := voigt_reuss_gap_identity (E₁ := E₁) (E₂ := E₂) hsum
  have hnonneg : 0 ≤ f₁ * f₂ * (E₁ - E₂) ^ 2 :=
    mul_nonneg (mul_nonneg hf₁ hf₂) (sq_nonneg (E₁ - E₂))
  linarith

/-- **2. `homogenisation.hill_bounds_bracket`**: any effective stiffness `E_eff` bounded
    below by Reuss and above by Voigt is strictly positive and satisfies `E_R ≤ E_eff ≤ E_V`. -/
theorem hill_bounds_bracket {f₁ f₂ E₁ E₂ E_eff : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hsum : f₁ + f₂ = 1)
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂)
    (hLo : reussMean f₁ f₂ E₁ E₂ ≤ E_eff)
    (hHi : E_eff ≤ voigtMean f₁ f₂ E₁ E₂) :
    0 < E_eff ∧
    reussMean f₁ f₂ E₁ E₂ ≤ E_eff ∧
    E_eff ≤ voigtMean f₁ f₂ E₁ E₂ ∧
    reussMean f₁ f₂ E₁ E₂ ≤ voigtMean f₁ f₂ E₁ E₂ :=
  ⟨lt_of_lt_of_le (reussMean_pos hf₁ hf₂ hsum hE₁ hE₂) hLo,
   hLo, hHi, reuss_le_voigt hf₁ hf₂ hsum hE₁ hE₂⟩

/-- **3. `homogenisation.hill_effective_passive_secondLaw`**: an effective elastic step
    with `E_eff ∈ [E_R, E_V]` and strain increment `Δε` has strictly positive effective stiffness
    (by `hill_bounds_bracket`), hence non-negative elastic dissipation `(1/2) * E_eff * Δε^2 ≥ 0`,
    and therefore enters the passive route (`Convex.PassiveRoute.passive_inequality_secondLaw`)
    as a `SecondLaw .transition`. -/
theorem hill_effective_passive_secondLaw {f₁ f₂ E₁ E₂ E_eff Δε : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hsum : f₁ + f₂ = 1)
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂)
    (hLo : reussMean f₁ f₂ E₁ E₂ ≤ E_eff)
    (hHi : E_eff ≤ voigtMean f₁ f₂ E₁ E₂)
    {old new : RealThermodynamicState}
    (hm : CoreMassCond ℝ RealThermodynamicState old new)
    (hb : (new.freeEnergy - old.freeEnergy) + (1 / 2 : ℝ) * E_eff * Δε ^ 2 ≤ 0) :
    SecondLaw .transition (.thermodynamic old new) := by
  have hE_pos : 0 < E_eff := (hill_bounds_bracket hf₁ hf₂ hsum hE₁ hE₂ hLo hHi).1
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by linarith
  have hD : 0 ≤ (1 / 2 : ℝ) * E_eff * Δε ^ 2 :=
    mul_nonneg (mul_nonneg hhalf (le_of_lt hE_pos)) (sq_nonneg Δε)
  exact passive_inequality_secondLaw hm hD hb

end UMST.HomogenisationBounds
