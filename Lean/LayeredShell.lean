-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
/-
  `LayeredShell` (FORMAL-LAYERED-SHELL-TRANSITION): instance theorem template showing that a
  layered shell compressed by a membrane is a `SecondLaw .transition` through the passive route
  whenever each layer's Helmholtz free energy ψᵢ(tᵢ) is convex in its thickness tᵢ.

  * `ThicknessConvexLayer` packages one layer's differentiable convex free-energy function ψ(t).
  * `layer_convex_step_bound`: convexity of ψ in thickness gives the secant-tangent upper bound
    ψ(t_new) − ψ(t_old) ≤ ψ′(t_new)·(t_new − t_old).
  * `layered_shell_convex_sum`: summing over an `n`-layer shell gives
    Ψ(t_new) − Ψ(t_old) ≤ ∑ᵢ ψᵢ′(t_new,i)·(t_new,i − t_old,i).
  * `layered_shell_membrane_transition`: when the membrane's compressive traction work plus
    non-negative dissipation D satisfies ∑ᵢ ψᵢ′(t_new,i)·(t_new,i − t_old,i) + D ≤ 0 inside the
    mass ball, the step is a `SecondLaw .transition` through `ConvexPhiChannels.inequality_secondLaw`.
  * `layered_shell_multichannel_transition`: composing directly with `ConvexPhiChannels.multi_secondLaw`
    for `m` convex GSM dissipation channels on the compressed layered shell.

  Zero Lean axioms; physics enters only as convexity in thickness and the single `SecondLaw` predicate.
-/

import ConvexPhiChannels

open Real Set UMST.ProcessFamily UMST.Core UMST.Real UMST.ConvexPhiDissipation UMST.ConvexPhiChannels

local notation "SecondLawₚ" => UMST.ProcessFamily.SecondLaw

namespace UMST.LayeredShell

/-- A single layer whose Helmholtz free energy `ψ` is convex and differentiable in thickness `t`. -/
structure ThicknessConvexLayer where
  ψ : ℝ → ℝ
  convex : ConvexOn ℝ univ ψ
  diff : Differentiable ℝ ψ

/-- Secant-tangent upper bound for a layer with free energy convex in thickness:
    ψ(t_new) − ψ(t_old) ≤ ψ′(t_new)·(t_new − t_old). -/
theorem layer_convex_step_bound (L : ThicknessConvexLayer) (tOld tNew : ℝ) :
    L.ψ tNew - L.ψ tOld ≤ deriv L.ψ tNew * (tNew - tOld) := by
  rcases lt_trichotomy tOld tNew with hlt | rfl | hgt
  · have hle := L.convex.slope_le_deriv (hx := mem_univ tOld) (hy := mem_univ tNew) hlt
      (L.diff.differentiableAt)
    dsimp [slope] at hle
    have hpos : 0 < tNew - tOld := sub_pos.mpr hlt
    have hmul := (inv_mul_le_iff₀ hpos).mp hle
    linarith [mul_comm (deriv L.ψ tNew) (tNew - tOld)]
  · simp
  · have hle := L.convex.deriv_le_slope (hx := mem_univ tNew) (hy := mem_univ tOld) hgt
      (L.diff.differentiableAt)
    dsimp [slope] at hle
    have hpos : 0 < tOld - tNew := sub_pos.mpr hgt
    have hmul : deriv L.ψ tNew * (tOld - tNew) ≤ L.ψ tOld - L.ψ tNew := by
      have h1 := (le_inv_mul_iff₀ hpos).mp hle
      linarith [mul_comm (deriv L.ψ tNew) (tOld - tNew)]
    linarith

/-- An `n`-layer shell: each layer carries a free energy convex in its thickness. -/
structure LayeredShellSpec (n : ℕ) where
  layer : Fin n → ThicknessConvexLayer

/-- Total Helmholtz free energy of the layered shell at thickness profile `t`. -/
noncomputable def shellFreeEnergy {n : ℕ} (S : LayeredShellSpec n) (t : Fin n → ℝ) : ℝ :=
  ∑ i, (S.layer i).ψ (t i)

/-- Membrane compressive traction work evaluated at the post-step thickness profile `tNew`:
    ∑ᵢ ψᵢ′(t_new,i)·(t_new,i − t_old,i). -/
noncomputable def membraneTractionWork {n : ℕ} (S : LayeredShellSpec n)
    (tOld tNew : Fin n → ℝ) : ℝ :=
  ∑ i, deriv (S.layer i).ψ (tNew i) * (tNew i - tOld i)

/-- Summing convexity across all `n` layers bounds the total free-energy change by the
    membrane compressive traction work. -/
theorem layered_shell_convex_sum {n : ℕ} (S : LayeredShellSpec n) (tOld tNew : Fin n → ℝ) :
    shellFreeEnergy S tNew - shellFreeEnergy S tOld ≤ membraneTractionWork S tOld tNew := by
  unfold shellFreeEnergy membraneTractionWork
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => layer_convex_step_bound (S.layer i) (tOld i) (tNew i)

/-- **Instance theorem template (passive route)**: a layered shell whose free energy is convex in
    thickness, compressed by a membrane with non-negative dissipation `D` satisfying
    `membraneTractionWork S tOld tNew + D ≤ 0` inside the mass ball, is a `SecondLaw .transition`. -/
theorem layered_shell_membrane_transition {n : ℕ} (S : LayeredShellSpec n)
    (tOld tNew : Fin n → ℝ) {D : ℝ} {old new : RealThermodynamicState}
    (hm : CoreMassCond ℝ RealThermodynamicState old new)
    (hOld : old.freeEnergy = shellFreeEnergy S tOld)
    (hNew : new.freeEnergy = shellFreeEnergy S tNew)
    (hD : 0 ≤ D)
    (hMem : membraneTractionWork S tOld tNew + D ≤ 0) :
    SecondLawₚ .transition (.thermodynamic old new) := by
  have hsum := layered_shell_convex_sum S tOld tNew
  have hbal : (new.freeEnergy - old.freeEnergy) + D ≤ 0 := by
    rw [hNew, hOld]
    linarith
  exact inequality_secondLaw ⟨hm, hD, hbal⟩

/-- **Multi-channel layered shell transition**: composing directly with `ConvexPhiChannels.multi_secondLaw`
    for `m` convex GSM dissipation channels on a membrane-compressed layered shell. -/
theorem layered_shell_multichannel_transition {n m : ℕ} (S : LayeredShellSpec n)
    (M : GsmMultiPotential m) (tOld tNew : Fin n → ℝ) (sDot : Fin m → ℝ)
    {old new : RealThermodynamicState}
    (hm : CoreMassCond ℝ RealThermodynamicState old new)
    (hOld : old.freeEnergy = shellFreeEnergy S tOld)
    (hNew : new.freeEnergy = shellFreeEnergy S tNew)
    (hMem : membraneTractionWork S tOld tNew + multiDissipationPower M sDot ≤ 0) :
    SecondLawₚ .transition (.thermodynamic old new) :=
  layered_shell_membrane_transition S tOld tNew hm hOld hNew (multi_dissipation_nonneg M sDot) hMem

end UMST.LayeredShell
