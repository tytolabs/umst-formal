-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

import HomogenisationBounds
import Mathlib.Tactic

/-!
  # SelectionBounds (`SEL-L3-BOUNDS-LEAN`)

  Voigt–Reuss, Hashin–Shtrikman, and Mori–Tanaka effective modulus bounds composed
  with `UMST.HomogenisationBounds`, plus the exact Ashby performance-index ordering
  lemma (zero floats, zero divisions in the ordering predicate).
-/

namespace UMST.SelectionBounds

/-- **selection.voigt_reuss_bracket**:
    Composes `UMST.HomogenisationBounds.reuss_le_voigt` directly: for positive phase
    moduli and convex volume fractions, `reussMean ≤ voigtMean`. -/
theorem voigt_reuss_bracket (f₁ f₂ E₁ E₂ : ℝ)
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hsum : f₁ + f₂ = 1)
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) :
    UMST.HomogenisationBounds.reussMean f₁ f₂ E₁ E₂ ≤
      UMST.HomogenisationBounds.voigtMean f₁ f₂ E₁ E₂ :=
  UMST.HomogenisationBounds.reuss_le_voigt hf₁ hf₂ hsum hE₁ hE₂

/-- Unified two-phase Hashin–Shtrikman / Mori–Tanaka rational family parametrised by
    reference stiffness `α ≥ 0` (where `α = 0` recovers Reuss, `α = 3 K₁ + 4 G₁` gives
    the lower Hashin–Shtrikman / Mori–Tanaka bound, `α = 3 K₂ + 4 G₂` gives the upper
    Hashin–Shtrikman bound, and `α → ∞` approaches Voigt). -/
noncomputable def hsEffective (f₁ f₂ K₁ K₂ α : ℝ) : ℝ :=
  (f₁ * K₁ * (α + 3 * K₂) + f₂ * K₂ * (α + 3 * K₁)) /
    (α + 3 * (f₁ * K₂ + f₂ * K₁))

/-- Lower Hashin–Shtrikman bulk modulus bound (`α = 3 K₁ + 4 G₁`). -/
noncomputable def hsLower (f₁ f₂ K₁ K₂ G₁ : ℝ) : ℝ :=
  hsEffective f₁ f₂ K₁ K₂ (3 * K₁ + 4 * G₁)

/-- Upper Hashin–Shtrikman bulk modulus bound (`α = 3 K₂ + 4 G₂`). -/
noncomputable def hsUpper (f₁ f₂ K₁ K₂ G₂ : ℝ) : ℝ :=
  hsEffective f₁ f₂ K₁ K₂ (3 * K₂ + 4 * G₂)

/-- Mori–Tanaka effective bulk modulus for spherical phase-2 inclusions in a phase-1 matrix. -/
noncomputable def moriTanakaBulk (f₁ f₂ K₁ K₂ G₁ : ℝ) : ℝ :=
  hsLower f₁ f₂ K₁ K₂ G₁

private theorem hs_denom_pos {f₁ f₂ K₁ K₂ α : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hsum : f₁ + f₂ = 1)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hα : 0 ≤ α) :
    0 < α + 3 * (f₁ * K₂ + f₂ * K₁) := by
  have hr := UMST.HomogenisationBounds.reussDenom_pos hf₁ hf₂ hsum hK₁ hK₂
  unfold UMST.HomogenisationBounds.reussDenom at hr
  linarith

/-- Monotonicity of the Hashin–Shtrikman family in the reference parameter `α`. -/
theorem hsEffective_mono {f₁ f₂ K₁ K₂ α₁ α₂ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hsum : f₁ + f₂ = 1)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hα₁ : 0 ≤ α₁) (hα₁₂ : α₁ ≤ α₂) :
    hsEffective f₁ f₂ K₁ K₂ α₁ ≤ hsEffective f₁ f₂ K₁ K₂ α₂ := by
  have hd₁ : 0 < α₁ + 3 * (f₁ * K₂ + f₂ * K₁) := hs_denom_pos hf₁ hf₂ hsum hK₁ hK₂ hα₁
  have hd₂ : 0 < α₂ + 3 * (f₁ * K₂ + f₂ * K₁) :=
    hs_denom_pos hf₁ hf₂ hsum hK₁ hK₂ (le_trans hα₁ hα₁₂)
  unfold hsEffective
  rw [div_le_div_iff₀ hd₁ hd₂]
  have hGap :
      (f₁ * K₁ * (α₂ + 3 * K₂) + f₂ * K₂ * (α₂ + 3 * K₁)) * (α₁ + 3 * (f₁ * K₂ + f₂ * K₁)) -
      (f₁ * K₁ * (α₁ + 3 * K₂) + f₂ * K₂ * (α₁ + 3 * K₁)) * (α₂ + 3 * (f₁ * K₂ + f₂ * K₁)) =
        3 * f₁ * f₂ * (K₂ - K₁) ^ 2 * (α₂ - α₁) := by
    have h1 : f₂ = 1 - f₁ := by linarith
    rw [h1]
    ring
  have hNonneg : 0 ≤ 3 * f₁ * f₂ * (K₂ - K₁) ^ 2 * (α₂ - α₁) := by
    have hsq : 0 ≤ (K₂ - K₁) ^ 2 := sq_nonneg (K₂ - K₁)
    have hda : 0 ≤ α₂ - α₁ := sub_nonneg.mpr hα₁₂
    positivity
  linarith

/-- At `α = 0`, `hsEffective` coincides identically with `reussMean`. -/
theorem hsEffective_zero_eq_reuss {f₁ f₂ K₁ K₂ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hsum : f₁ + f₂ = 1)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    hsEffective f₁ f₂ K₁ K₂ 0 = UMST.HomogenisationBounds.reussMean f₁ f₂ K₁ K₂ := by
  have hr : 0 < f₁ * K₂ + f₂ * K₁ := by
    have h := UMST.HomogenisationBounds.reussDenom_pos hf₁ hf₂ hsum hK₁ hK₂
    exact h
  unfold hsEffective UMST.HomogenisationBounds.reussMean UMST.HomogenisationBounds.reussDenom
  have hr' : f₁ * K₂ + f₂ * K₁ ≠ 0 := ne_of_gt hr
  have h3 : 0 + 3 * (f₁ * K₂ + f₂ * K₁) ≠ 0 := by linarith
  field_simp [hr', h3]
  have h1 : f₂ = 1 - f₁ := by linarith
  rw [h1]
  ring

/-- For every `α ≥ 0`, `hsEffective` is bounded above by `voigtMean`. -/
theorem hsEffective_le_voigt {f₁ f₂ K₁ K₂ α : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hsum : f₁ + f₂ = 1)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hα : 0 ≤ α) :
    hsEffective f₁ f₂ K₁ K₂ α ≤ UMST.HomogenisationBounds.voigtMean f₁ f₂ K₁ K₂ := by
  have hd : 0 < α + 3 * (f₁ * K₂ + f₂ * K₁) := hs_denom_pos hf₁ hf₂ hsum hK₁ hK₂ hα
  unfold hsEffective UMST.HomogenisationBounds.voigtMean
  rw [div_le_iff₀ hd]
  have hDiff :
      (f₁ * K₁ + f₂ * K₂) * (α + 3 * (f₁ * K₂ + f₂ * K₁)) -
      (f₁ * K₁ * (α + 3 * K₂) + f₂ * K₂ * (α + 3 * K₁)) =
        3 * f₁ * f₂ * (K₂ - K₁) ^ 2 := by
    have h1 : f₂ = 1 - f₁ := by linarith
    rw [h1]
    ring
  have hNonneg : 0 ≤ 3 * f₁ * f₂ * (K₂ - K₁) ^ 2 := by
    have hsq : 0 ≤ (K₂ - K₁) ^ 2 := sq_nonneg (K₂ - K₁)
    positivity
  linarith

/-- **selection.hashin_shtrikman_within_voigt_reuss**:
    For well-ordered isotropic phases (`0 < K₁ ≤ K₂`, `0 < G₁ ≤ G₂`), the Hashin–Shtrikman
    bounds strictly nest inside Voigt–Reuss:
    `reussMean ≤ hsLower ≤ hsUpper ≤ voigtMean`. -/
theorem hashin_shtrikman_within_voigt_reuss (f₁ f₂ K₁ K₂ G₁ G₂ : ℝ)
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hsum : f₁ + f₂ = 1)
    (hK₁ : 0 < K₁) (hK₁₂ : K₁ ≤ K₂) (hG₁ : 0 < G₁) (hG₁₂ : G₁ ≤ G₂) :
    UMST.HomogenisationBounds.reussMean f₁ f₂ K₁ K₂ ≤ hsLower f₁ f₂ K₁ K₂ G₁ ∧
    hsLower f₁ f₂ K₁ K₂ G₁ ≤ hsUpper f₁ f₂ K₁ K₂ G₂ ∧
    hsUpper f₁ f₂ K₁ K₂ G₂ ≤ UMST.HomogenisationBounds.voigtMean f₁ f₂ K₁ K₂ := by
  have hK₂ : 0 < K₂ := lt_of_lt_of_le hK₁ hK₁₂
  have hα₁ : 0 ≤ 3 * K₁ + 4 * G₁ := by linarith
  have hα₂ : 0 ≤ 3 * K₂ + 4 * G₂ := by linarith
  have hα₁₂ : 3 * K₁ + 4 * G₁ ≤ 3 * K₂ + 4 * G₂ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← hsEffective_zero_eq_reuss hf₁ hf₂ hsum hK₁ hK₂]
    exact hsEffective_mono hf₁ hf₂ hsum hK₁ hK₂ le_rfl hα₁
  · exact hsEffective_mono hf₁ hf₂ hsum hK₁ hK₂ hα₁ hα₁₂
  · exact hsEffective_le_voigt hf₁ hf₂ hsum hK₁ hK₂ hα₂

/-- **selection.mori_tanaka_bounds**:
    Mori–Tanaka effective bulk modulus equals `hsLower` and lies inside `[reussMean, voigtMean]`. -/
theorem mori_tanaka_bounds (f₁ f₂ K₁ K₂ G₁ G₂ : ℝ)
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hsum : f₁ + f₂ = 1)
    (hK₁ : 0 < K₁) (hK₁₂ : K₁ ≤ K₂) (hG₁ : 0 < G₁) (hG₁₂ : G₁ ≤ G₂) :
    moriTanakaBulk f₁ f₂ K₁ K₂ G₁ = hsLower f₁ f₂ K₁ K₂ G₁ ∧
    UMST.HomogenisationBounds.reussMean f₁ f₂ K₁ K₂ ≤ moriTanakaBulk f₁ f₂ K₁ K₂ G₁ ∧
    moriTanakaBulk f₁ f₂ K₁ K₂ G₁ ≤ UMST.HomogenisationBounds.voigtMean f₁ f₂ K₁ K₂ := by
  have h := hashin_shtrikman_within_voigt_reuss f₁ f₂ K₁ K₂ G₁ G₂ hf₁ hf₂ hsum hK₁ hK₁₂ hG₁ hG₁₂
  exact ⟨rfl, h.1, le_trans h.2.1 h.2.2⟩

/-- **selection.ashby_exact_order**:
    Exact division-free Ashby performance-index ordering (`M = E / ρ^p`, covering tie `p=1`,
    beam `p=2`, plate `p=3`): `E₁ / ρ₁^p ≤ E₂ / ρ₂^p ↔ E₁ * ρ₂^p ≤ E₂ * ρ₁^p`, and
    stiffer-and-lighter materials strictly/weakly dominate in Ashby index. -/
theorem ashby_exact_order (E₁ E₂ ρ₁ ρ₂ : ℚ) (p : ℕ)
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    (E₁ / ρ₁ ^ p ≤ E₂ / ρ₂ ^ p ↔ E₁ * ρ₂ ^ p ≤ E₂ * ρ₁ ^ p) ∧
    (0 ≤ E₁ → E₁ ≤ E₂ → ρ₂ ≤ ρ₁ → E₁ / ρ₁ ^ p ≤ E₂ / ρ₂ ^ p) := by
  have hp₁ : 0 < ρ₁ ^ p := pow_pos hρ₁ p
  have hp₂ : 0 < ρ₂ ^ p := pow_pos hρ₂ p
  have hIff : E₁ / ρ₁ ^ p ≤ E₂ / ρ₂ ^ p ↔ E₁ * ρ₂ ^ p ≤ E₂ * ρ₁ ^ p :=
    div_le_div_iff₀ hp₁ hp₂
  refine ⟨hIff, fun hE₁ hE₁₂ hρ₂₁ => ?_⟩
  rw [hIff]
  have hPow : ρ₂ ^ p ≤ ρ₁ ^ p := pow_le_pow_left₀ (le_of_lt hρ₂) hρ₂₁ p
  calc
    E₁ * ρ₂ ^ p ≤ E₁ * ρ₁ ^ p := mul_le_mul_of_nonneg_left hPow hE₁
    _ ≤ E₂ * ρ₁ ^ p := mul_le_mul_of_nonneg_right hE₁₂ (le_of_lt hp₁)

end UMST.SelectionBounds
