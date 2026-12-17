-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# FluidDissipation (FORMAL-FLUID-DISSIPATION-PASSIVE)

Passive viscous dissipation potentials for Newtonian, Bingham, and Herschel-Bulkley fluids.
-/

namespace UMST.FluidDissipation

def newtonianPhi (mu d : ℚ) : ℚ := mu * d * d

def herschelBulkleyPhi (tauY k gamma : ℚ) : ℚ := tauY * gamma + k * gamma * gamma

/-- **fluid_dissipation.newtonian_nonneg**:
    Newtonian viscous potential `mu * d * d` is non-negative for `mu ≥ 0` and vanishes at `d = 0`. -/
theorem newtonian_phi_nonneg (mu d : ℚ) (hMu : 0 ≤ mu) :
    0 ≤ newtonianPhi mu d ∧ newtonianPhi mu 0 = 0 := by
  unfold newtonianPhi
  constructor
  · have hSq : 0 ≤ d * d := mul_self_nonneg d
    have hMul : 0 ≤ mu * (d * d) := mul_nonneg hMu hSq
    linarith [show mu * d * d = mu * (d * d) by ring]
  · ring

/-- **fluid_dissipation.herschel_bulkley_nonneg**:
    Generalised-Newtonian potential `tauY * gamma + k * gamma^2` is non-negative for
    `tauY ≥ 0`, `k ≥ 0`, `gamma ≥ 0` and vanishes at `gamma = 0`. -/
theorem herschel_bulkley_nonneg (tauY k gamma : ℚ)
    (hTau : 0 ≤ tauY) (hK : 0 ≤ k) (hG : 0 ≤ gamma) :
    0 ≤ herschelBulkleyPhi tauY k gamma ∧ herschelBulkleyPhi tauY k 0 = 0 := by
  unfold herschelBulkleyPhi
  constructor
  · have h1 : 0 ≤ tauY * gamma := mul_nonneg hTau hG
    have h2 : 0 ≤ k * gamma := mul_nonneg hK hG
    have h3 : 0 ≤ k * gamma * gamma := mul_nonneg h2 hG
    linarith
  · ring

/-- **fluid_dissipation.negative_viscosity_refused**:
    Negative viscosity `mu < 0` with nonzero strain rate `d ≠ 0` yields strictly negative
    dissipation `mu * d * d < 0` and is refused by the passive route. -/
theorem negative_viscosity_refused (mu d : ℚ) (hMu : mu < 0) (hd : d ≠ 0) :
    newtonianPhi mu d < 0 := by
  unfold newtonianPhi
  have hSq : 0 < d * d := mul_self_pos.mpr hd
  have hNeg : mu * (d * d) < 0 := mul_neg_of_neg_of_pos hMu hSq
  linarith [show mu * d * d = mu * (d * d) by ring]

end UMST.FluidDissipation
