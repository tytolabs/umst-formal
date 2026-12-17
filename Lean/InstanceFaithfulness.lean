-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Instance Faithfulness and Non-Increasing Predictive Divergence
(FORMAL-INSTANCE-FAITHFULNESS-NON-INCREASING-ERROR)

Four-language formalization of closed-loop observation conditioning over exact rationals `ℚ`:
1. `conditioning_non_increasing`: conditioning with info gain `ig ≥ 0` does not increase divergence
2. `divergence_nonneg`: conditioned divergence remains non-negative (`ig ≤ divBefore`)
3. `observation_bit_cost_floor`: `nBits ≥ 0` observation bits cost at least `nBits * kTln2 ≥ 0`
4. `sequential_updates_monotone`: chaining two conditioning updates is monotonically non-increasing
-/

namespace UMST.InstanceFaithfulness

/-- 1. `instance_faithfulness.conditioning_non_increasing`:
    Conditioning on a new observation with non-negative information gain `0 ≤ ig`
    does not increase predictive divergence. -/
theorem conditioning_non_increasing
    (divBefore ig : ℚ)
    (hig : 0 ≤ ig) :
    divBefore - ig ≤ divBefore := by
  linarith

/-- 2. `instance_faithfulness.divergence_nonneg`:
    When information gain does not exceed prior divergence (`ig ≤ divBefore`),
    posterior divergence remains non-negative. -/
theorem divergence_nonneg
    (divBefore ig : ℚ)
    (hbound : ig ≤ divBefore) :
    0 ≤ divBefore - ig := by
  linarith

/-- 3. `instance_faithfulness.observation_bit_cost_floor`:
    Measuring `nBits ≥ 0` bits at Landauer cost `kTln2 ≥ 0` per bit imposes a
    non-negative thermodynamic cost floor `0 ≤ nBits * kTln2 ≤ cost`. -/
theorem observation_bit_cost_floor
    (nBits kTln2 cost : ℚ)
    (hn : 0 ≤ nBits) (hkt : 0 ≤ kTln2)
    (hcost : nBits * kTln2 ≤ cost) :
    0 ≤ nBits * kTln2 ∧ 0 ≤ cost := by
  have hprod : 0 ≤ nBits * kTln2 := mul_nonneg hn hkt
  exact ⟨hprod, le_trans hprod hcost⟩

/-- 4. `instance_faithfulness.sequential_updates_monotone`:
    Chaining two conditioning updates (`0 ≤ ig1`, `0 ≤ ig2`) monotonically reduces
    predictive divergence: `div0 - ig1 - ig2 ≤ div0 - ig1 ≤ div0`. -/
theorem sequential_updates_monotone
    (div0 ig1 ig2 : ℚ)
    (h1 : 0 ≤ ig1) (h2 : 0 ≤ ig2) :
    div0 - ig1 - ig2 ≤ div0 - ig1 ∧ div0 - ig1 ≤ div0 := by
  constructor <;> linarith

end UMST.InstanceFaithfulness
