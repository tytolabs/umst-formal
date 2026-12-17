-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Exergy Relative to an Environment Object (FORMAL-EXERGY-RELATIVE-TO-ENVIRONMENT)

Four-language formalization of exergy relative to a reference environment object over exact
rationals `ℚ` (laws S1–S7):
1. `nonneg_and_zero_at_eq`: exergy is non-negative and zero identically at equilibrium (`psi = psi_eq`)
2. `net_work_bound`: `work_out - cost_in ≤ exergy` when `work_out ≤ exergy` and `cost_in ≥ landauer + measure_fb ≥ 0`
3. `additive_over_tensor`: exergy is additive over the tensor of independent systems sharing one environment
4. `store_positive_metastable`: a metastable store with `psi_eq < psi` has strictly positive exergy
5. `composition_preserves_bound`: composing two stores / gluing two phases preserves the net-work bound
6. `environment_relative_shift`: shifting the environment shifts exergy by `psi_eq1 - psi_eq2`
7. `szilard_bit_bound`: on the uniform-bit / Szilard instance, extracted work is bounded by information exergy `kTln2`
-/

namespace UMST.ExergyEnvironment

/-- Exergy of a state with free energy `psi` relative to an environment at `psi_eq`. -/
def exergy (psi psi_eq : ℚ) : ℚ :=
  psi - psi_eq

/-- Net work extracted: released work minus excitation cost. -/
def netWork (work_out cost_in : ℚ) : ℚ :=
  work_out - cost_in

/-- 1. `exergy.nonneg_and_zero_at_eq` (S1):
    Exergy is non-negative for every admissible state (`psi_eq ≤ psi`) and zero at equilibrium. -/
theorem nonneg_and_zero_at_eq
    (psi psi_eq : ℚ)
    (hge : psi_eq ≤ psi) :
    0 ≤ exergy psi psi_eq ∧ exergy psi_eq psi_eq = 0 := by
  unfold exergy
  constructor <;> linarith

/-- 2. `exergy.net_work_bound` (S2):
    Work released minus excitation cost is at most the exergy, with excitation cost bounded
    below by Landauer erasure plus measurement feedback (`0 ≤ landauer`, `0 ≤ measure_fb`). -/
theorem net_work_bound
    (psi psi_eq work_out cost_in landauer measure_fb : ℚ)
    (hwork : work_out ≤ exergy psi psi_eq)
    (hland : 0 ≤ landauer)
    (hmeas : 0 ≤ measure_fb)
    (hcost : landauer + measure_fb ≤ cost_in) :
    netWork work_out cost_in ≤ exergy psi psi_eq := by
  unfold netWork exergy at *
  linarith

/-- 3. `exergy.additive_over_tensor` (S3):
    Exergy is additive over the tensor of two independent systems sharing one environment. -/
theorem additive_over_tensor
    (psi1 psi2 psi_eq1 psi_eq2 : ℚ) :
    exergy (psi1 + psi2) (psi_eq1 + psi_eq2) =
      exergy psi1 psi_eq1 + exergy psi2 psi_eq2 := by
  unfold exergy
  ring

/-- 4. `exergy.store_positive_metastable` (S4):
    A metastable store (`psi_eq < psi`) has strictly positive exergy. -/
theorem store_positive_metastable
    (psi psi_eq : ℚ)
    (hmeta : psi_eq < psi) :
    0 < exergy psi psi_eq := by
  unfold exergy
  linarith

/-- 5. `exergy.composition_preserves_bound` (S5):
    Composing two stores / gluing two phases preserves the net-work bound. -/
theorem composition_preserves_bound
    (w1 c1 e1 w2 c2 e2 : ℚ)
    (hb1 : netWork w1 c1 ≤ e1)
    (hb2 : netWork w2 c2 ≤ e2) :
    netWork (w1 + w2) (c1 + c2) ≤ e1 + e2 := by
  unfold netWork at *
  linarith

/-- 6. `exergy.environment_relative_shift` (S6):
    Changing the reference environment from `psi_eq1` to `psi_eq2` shifts exergy by
    `psi_eq1 - psi_eq2` (category of matter is relative to its environment object). -/
theorem environment_relative_shift
    (psi psi_eq1 psi_eq2 : ℚ) :
    exergy psi psi_eq2 = exergy psi psi_eq1 + (psi_eq1 - psi_eq2) := by
  unfold exergy
  ring

/-- 7. `exergy.szilard_bit_bound` (S7):
    On the uniform-bit / Szilard instance with Landauer bit energy `kTln2 ≥ 0`,
    any work extraction bounded by `kTln2` with non-negative erasure/measurement cost
    satisfies `netWork work_out cost_in ≤ kTln2`. -/
theorem szilard_bit_bound
    (kTln2 work_out cost_in : ℚ)
    (_hkt : 0 ≤ kTln2)
    (hwork : work_out ≤ kTln2)
    (hcost : 0 ≤ cost_in) :
    netWork work_out cost_in ≤ kTln2 := by
  unfold netWork
  linarith

end UMST.ExergyEnvironment
