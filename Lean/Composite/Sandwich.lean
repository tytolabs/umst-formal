-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
/-
  UMST-Formal: Composite/Sandwich.lean

  The stiffnesses of a sandwich panel per unit width, with two faces of thickness `t` and modulus `E` centred at
  `±d/2` (`d = t_c + t`) around a core of thickness `t_c` and shear modulus `G`.

  * `face_integral` (row `sandwich.face_integral`): the antiderivative `F z = z³/3` of the second moment integrand
    gives `2·E·(F(d/2 + t/2) − F(d/2 − t/2)) = E·t·d²/2 + E·t³/6` as an identity of exact rationals; the
    interval integral of Mathlib over the reals is the research bridge `Research/SandwichFaceIntegral.lean`.
  * `shear_energy_equivalent` (row `sandwich.shear_energy_equivalent`): a core sheared uniformly by the stress
    `τ = Q/d` stores `τ²·t_c/(2G)` per unit length, which equals `Q²/(2S)` for `S = G·d²/t_c`.
  * `passive_bounds` (row `sandwich.passive_bounds`; the convexity gap, the signs and the forward relaxation are
    conjuncts proved inside it): for `E, G ≥ 0` the elastic energy `ψ = ½(D·κ² + S·γ²)` is convex with ψ(0) = 0,
    `D, S ≥ 0`, and the passive route (`Convex.PassiveRoute.passive_secondLaw_iff`) turns the relaxation of ψ to the
    natural state into a `SecondLaw` step exactly when `D, S ≥ 0` (backward: `Constants.SecondLawElastic`).

  The first two statements carry no SecondLaw case: they are proved Definitions. The third is a Bound by SecondLaw.
  Zero Lean axioms, no `sorry`.
-/

import Convex.PassiveRoute
import Constants.SecondLawElastic

open UMST.ProcessFamily UMST.Core UMST.Real UMST.Convex.PassiveRoute

namespace UMST.Composite.Sandwich

/-- The antiderivative `z³/3` of `z²`. -/
def antiderivSq {α : Type*} [Field α] (z : α) : α := z ^ 3 / 3

/-- Bending rigidity per unit width of two faces of thickness `t` and modulus `E` at distance `d` between centres. -/
def bendingRigidity {α : Type*} [Field α] (E t d : α) : α := E * t * d ^ 2 / 2 + E * t ^ 3 / 6

/-- Shear stiffness per unit width of a core of thickness `tc` and shear modulus `G` between faces `d` apart. -/
def shearStiffness {α : Type*} [Field α] (G d tc : α) : α := G * d ^ 2 / tc

/-- **Face integral** (`sandwich.face_integral`): the exact antiderivative difference over the face
    `[d/2 − t/2, d/2 + t/2]`, doubled for the two faces, is `E·t·d²/2 + E·t³/6`. -/
theorem face_integral (E t d : ℚ) :
    2 * E * (antiderivSq (d / 2 + t / 2) - antiderivSq (d / 2 - t / 2)) = bendingRigidity E t d := by
  unfold antiderivSq bendingRigidity
  ring

/-- **Shear energy equivalence** (`sandwich.shear_energy_equivalent`): the core energy per unit length at the
    stress `Q/d` equals `Q²/(2S)` for `S = G·d²/t_c`. -/
theorem shear_energy_equivalent (G d tc Q : ℚ) (hG : G ≠ 0) (hd : d ≠ 0) (_htc : tc ≠ 0) :
    (Q / d) ^ 2 * tc / (2 * G) = Q ^ 2 / (2 * shearStiffness G d tc) := by
  unfold shearStiffness
  field_simp
  left
  ring

/-- The elastic energy of curvature `κ` and shear strain `γ`: `½·D·κ² + ½·S·γ²`. -/
noncomputable def psi (D S κ γ : ℝ) : ℝ := 1 / 2 * D * κ ^ 2 + 1 / 2 * S * γ ^ 2

/-- **Passive bounds** (`sandwich.passive_bounds`): the elastic energy `ψ` vanishes at the natural state; for
    `D, S ≥ 0` it lies below its chords (the convexity gap is `λ(1−λ)/2 · (D·Δκ² + S·Δγ²)`); for `E, G ≥ 0`,
    `t ≥ 0` and `t_c > 0` the rigidity and the stiffness are non-negative; inside the mass ball of the gate the
    relaxation of `ψ` to the natural state is a `SecondLaw` step when `D, S ≥ 0` (the passive route); and a panel
    whose energy relaxes passively from every curvature and shear strain has `D ≥ 0` and `S ≥ 0`. -/
theorem passive_bounds (ρ ρ' D S : ℝ) :
    psi D S 0 0 = 0 ∧
    (0 ≤ D → 0 ≤ S → ∀ l : ℝ, 0 ≤ l → l ≤ 1 → ∀ k1 g1 k2 g2 : ℝ,
      psi D S (l * k1 + (1 - l) * k2) (l * g1 + (1 - l) * g2) ≤ l * psi D S k1 g1 + (1 - l) * psi D S k2 g2) ∧
    (∀ E G t d tc : ℝ, 0 ≤ E → 0 ≤ G → 0 ≤ t → 0 < tc →
      0 ≤ bendingRigidity E t d ∧ 0 ≤ shearStiffness G d tc) ∧
    (0 ≤ D → 0 ≤ S → ∀ κ γ : ℝ, CoreMassCond ℝ RealThermodynamicState ⟨ρ, psi D S κ γ⟩ ⟨ρ', 0⟩ →
      SecondLaw .transition (.thermodynamic ⟨ρ, psi D S κ γ⟩ ⟨ρ', 0⟩)) ∧
    ((∀ κ γ : ℝ, SecondLaw .transition (.thermodynamic ⟨ρ, psi D S κ γ⟩ ⟨ρ', 0⟩)) → 0 ≤ D ∧ 0 ≤ S) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold psi
    ring
  · intro hD hS l hl0 hl1 k1 g1 k2 g2
    have h : l * psi D S k1 g1 + (1 - l) * psi D S k2 g2
        - psi D S (l * k1 + (1 - l) * k2) (l * g1 + (1 - l) * g2) =
        l * (1 - l) / 2 * (D * (k1 - k2) ^ 2 + S * (g1 - g2) ^ 2) := by
      unfold psi
      ring
    have hl : 0 ≤ l * (1 - l) := mul_nonneg hl0 (by linarith)
    have : 0 ≤ l * (1 - l) / 2 * (D * (k1 - k2) ^ 2 + S * (g1 - g2) ^ 2) := by positivity
    linarith
  · intro E G t d tc hE hG ht htc
    unfold bendingRigidity shearStiffness
    constructor <;> positivity
  · intro hD hS κ γ hm
    refine (passive_secondLaw_iff (passiveBalance_released hm)).2 ?_
    show 0 ≤ psi D S κ γ - 0
    unfold psi
    have h1 : 0 ≤ 1 / 2 * D * κ ^ 2 := by positivity
    have h2 : 0 ≤ 1 / 2 * S * γ ^ 2 := by positivity
    linarith
  · exact fun h => UMST.Constants.SecondLawElastic.twoMode_stiffness_nonneg h

end UMST.Composite.Sandwich
