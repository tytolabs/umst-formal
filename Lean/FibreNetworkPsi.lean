-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

import Mathlib.Tactic

/-!
  # FibreNetworkPsi (`FORMAL-FIBRE-NETWORK-PSI-CONVEX`)

  van Wyk (1946) fibre-network compression free energy `ψ(ν) = C * (ν - ν₀)³`
  on the compressive domain `ν ≥ ν₀ ≥ 0` (`C ≥ 0`), with derivative
  `ψ'(ν) = 3 * C * (ν - ν₀)²`:
  1. `van_wyk_psi_nonneg`: `ψ(ν) ≥ 0` on `ν ≥ ν₀`.
  2. `van_wyk_psi_convex`: exact supporting-line convexity
     `ψ(ν₁) + ψ'(ν₁) * (ν₂ - ν₁) ≤ ψ(ν₂)` for all `ν₁, ν₂ ≥ ν₀` (entering the
     passive `SecondLaw` route).
  3. `van_wyk_outside_domain_refused`: any volume fraction `ν < ν₀` below the
     free fibre volume fraction is refused as a typed value (`FibreEval.refused`).
-/

namespace UMST.FibreNetworkPsi

/-- Typed evaluation result for the van Wyk fibre-network free energy. -/
inductive FibreEval where
  | admitted (psi : ℚ)
  | refused
  deriving DecidableEq, Repr

/-- van Wyk compression free energy `ψ(ν) = c * (ν - ν₀)³`. -/
def vanWykPsi (c nu0 nu : ℚ) : ℚ :=
  c * (nu - nu0) ^ 3

/-- Derivative `ψ'(ν) = 3 * c * (ν - ν₀)²` (compressive stress response). -/
def vanWykDpsi (c nu0 nu : ℚ) : ℚ :=
  3 * c * (nu - nu0) ^ 2

/-- Checked domain evaluation: admits iff `nu0 ≤ nu` and `0 ≤ c`. -/
def evalVanWyk (c nu0 nu : ℚ) : FibreEval :=
  if nu0 ≤ nu ∧ 0 ≤ c then FibreEval.admitted (vanWykPsi c nu0 nu) else FibreEval.refused

/-- **fibre_network.psi_nonneg**:
    On the compressive domain `nu ≥ nu0` with `c ≥ 0`, `vanWykPsi c nu0 nu ≥ 0`. -/
theorem van_wyk_psi_nonneg (c nu0 nu : ℚ) (hC : 0 ≤ c) (hDom : nu0 ≤ nu) :
    0 ≤ vanWykPsi c nu0 nu := by
  unfold vanWykPsi
  have hDiff : 0 ≤ nu - nu0 := sub_nonneg.mpr hDom
  exact mul_nonneg hC (pow_nonneg hDiff 3)

/-- **fibre_network.psi_convex**:
    Exact supporting-line convexity of the van Wyk free energy on `nu1, nu2 ≥ nu0`:
    `ψ(ν₂) - ψ(ν₁) - ψ'(ν₁)(ν₂ - ν₁) = c * (ν₂ - ν₁)² * ((ν₂ - ν₀) + 2(ν₁ - ν₀)) ≥ 0`. -/
theorem van_wyk_psi_convex (c nu0 nu1 nu2 : ℚ)
    (hC : 0 ≤ c) (h1 : nu0 ≤ nu1) (h2 : nu0 ≤ nu2) :
    vanWykPsi c nu0 nu1 + vanWykDpsi c nu0 nu1 * (nu2 - nu1) ≤ vanWykPsi c nu0 nu2 := by
  unfold vanWykPsi vanWykDpsi
  have hGap :
      c * (nu2 - nu0) ^ 3 - (c * (nu1 - nu0) ^ 3 + 3 * c * (nu1 - nu0) ^ 2 * (nu2 - nu1)) =
        c * (nu2 - nu1) ^ 2 * ((nu2 - nu0) + 2 * (nu1 - nu0)) := by
    ring
  have hSq : 0 ≤ (nu2 - nu1) ^ 2 := sq_nonneg (nu2 - nu1)
  have hLin : 0 ≤ (nu2 - nu0) + 2 * (nu1 - nu0) := by linarith
  have hNonneg : 0 ≤ c * (nu2 - nu1) ^ 2 * ((nu2 - nu0) + 2 * (nu1 - nu0)) :=
    mul_nonneg (mul_nonneg hC hSq) hLin
  linarith

/-- **fibre_network.outside_domain_refused**:
    Any volume fraction `nu < nu0` below the free fibre fraction is refused as `FibreEval.refused`. -/
theorem van_wyk_outside_domain_refused (c nu0 nu : ℚ) (hOut : nu < nu0) :
    evalVanWyk c nu0 nu = FibreEval.refused := by
  unfold evalVanWyk
  have hNot : ¬ (nu0 ≤ nu ∧ 0 ≤ c) := fun h => not_le_of_gt hOut h.1
  simp [hNot]

end UMST.FibreNetworkPsi
