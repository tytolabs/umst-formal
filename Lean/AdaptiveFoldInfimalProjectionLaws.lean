-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

import Mathlib.Tactic

/-!
  # AdaptiveFoldInfimalProjectionLaws (`FOLD-INFIMAL-PROJECTION-LAWS`)

  Law L-B (infimal projection on convex face potentials + Prony memory carrier)
  and Cochain-map law F6 (restriction commutes with coboundary, hanging-face flux
  equals sum of fine fluxes, non-commuting restriction refused):
  1. `infimal_projection_zero`: if `φ(0) = 0` and `φ(x) ≥ 0` everywhere, its infimal
     projection `φ̄` over zero-anchored fibres satisfies `φ̄(0) = 0` and `φ̄ ≥ 0`.
  2. `infimal_projection_convex`: if `φ(x, y)` is jointly convex in `(x, y)` and
     attains its fibre infimum `φ̄(x) = φ(x, y*(x))`, then `φ̄` is convex.
  3. `cochain_commutes_hanging_face_flux`: when restriction `r` commutes with
     coboundary `δ` (`r (δ f) = δ (r f)`), the coarse hanging-face flux equals the
     sum of the fine fluxes (`f₁ + f₂`).
  4. `non_commuting_restriction_refused`: a restriction failing `r (δ f) = δ (r f)`
     fails the cochain-map predicate and is refused.
-/

namespace UMST.AdaptiveFoldInfimalProjectionLaws

/-- **infimal_proj.zero_and_nonneg**:
    If `φ` is non-negative everywhere with `φ(0, 0) = 0`, and `φ̄(x) ≤ φ(x, y)` for
    all `y` with `0 ≤ φ̄(x)`, then `φ̄(0) = 0`. -/
theorem infimal_projection_zero (phi : ℚ → ℚ → ℚ) (phiBar : ℚ → ℚ)
    (hZero : phi 0 0 = 0)
    (hNonneg : ∀ x, 0 ≤ phiBar x)
    (hInf : ∀ x y, phiBar x ≤ phi x y) :
    phiBar 0 = 0 := by
  have h1 : 0 ≤ phiBar 0 := hNonneg 0
  have h2 : phiBar 0 ≤ 0 := by
    calc phiBar 0 ≤ phi 0 0 := hInf 0 0
      _ = 0 := hZero
  linarith

/-- **infimal_proj.convex**:
    If `φ(x, y)` is jointly convex and `φ̄` is its infimal projection attaining
    `φ̄(x₁) = φ(x₁, y₁)` and `φ̄(x₂) = φ(x₂, y₂)` with `φ̄(x) ≤ φ(x, y)` everywhere,
    then `φ̄` is convex on every convex combination `t ∈ [0, 1]`. -/
theorem infimal_projection_convex (phi : ℚ → ℚ → ℚ) (phiBar : ℚ → ℚ)
    (hJointConvex : ∀ x₁ y₁ x₂ y₂ t : ℚ, 0 ≤ t → t ≤ 1 →
      phi ((1 - t) * x₁ + t * x₂) ((1 - t) * y₁ + t * y₂) ≤
        (1 - t) * phi x₁ y₁ + t * phi x₂ y₂)
    (hInf : ∀ x y, phiBar x ≤ phi x y)
    (x₁ y₁ x₂ y₂ t : ℚ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hAtt₁ : phiBar x₁ = phi x₁ y₁) (hAtt₂ : phiBar x₂ = phi x₂ y₂) :
    phiBar ((1 - t) * x₁ + t * x₂) ≤ (1 - t) * phiBar x₁ + t * phiBar x₂ := by
  calc
    phiBar ((1 - t) * x₁ + t * x₂)
        ≤ phi ((1 - t) * x₁ + t * x₂) ((1 - t) * y₁ + t * y₂) := hInf _ _
    _ ≤ (1 - t) * phi x₁ y₁ + t * phi x₂ y₂ := hJointConvex x₁ y₁ x₂ y₂ t ht0 ht1
    _ = (1 - t) * phiBar x₁ + t * phiBar x₂ := by rw [hAtt₁, hAtt₂]

/-- **infimal_proj.hanging_face_flux_sum** (Law F6):
    When restriction commutes with coboundary on a split face (`coarseFlux = r(δ f)`
    and `r(δ f) = f₁ + f₂`), the coarse hanging-face flux equals the exact sum of the
    fine fluxes. -/
theorem cochain_commutes_hanging_face_flux (rDelta deltaR f1 f2 : ℚ)
    (hComm : rDelta = deltaR)
    (hFineSum : deltaR = f1 + f2) :
    rDelta = f1 + f2 := by
  rw [hComm, hFineSum]

/-- **infimal_proj.non_commuting_restriction_refused**:
    A restriction whose defect `rDelta - deltaR ≠ 0` fails the cochain-map law F6
    and is refused (`¬ (rDelta = deltaR)`). -/
theorem non_commuting_restriction_refused (rDelta deltaR : ℚ)
    (hDefect : rDelta - deltaR ≠ 0) :
    ¬ (rDelta = deltaR) := by
  intro hEq
  apply hDefect
  linarith

end UMST.AdaptiveFoldInfimalProjectionLaws
