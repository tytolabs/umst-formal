-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# AdaptiveFoldBlackboxFunctor (FOLD-BLACKBOX-FUNCTOR, Law L-C, Baez-Fong)

Four-language formalization of black-boxing of linear passive sub-diagrams with the
commuting functor law for parallel and series composition under exact rational arithmetic:
1. `blackbox_preserves_passivity`: passive sub-diagram (`0 ≤ g`) has non-negative dissipation `g * x^2 ≥ 0`.
2. `blackbox_parallel_functor_law`: parallel composition commutes with black-boxing (`(g1 + g2) * x^2 = g1 * x^2 + g2 * x^2`) and preserves passivity.
3. `blackbox_series_functor_law`: series composition commutes with black-boxing (`(r1 + r2) * j^2 = r1 * j^2 + r2 * j^2`) and refuses non-passive `g < 0` at `x ≠ 0`.
-/

namespace UMST.AdaptiveFoldBlackboxFunctor

def blackboxPower (g x : ℚ) : ℚ := g * x * x

/-- **fold_blackbox.preserves_passivity**:
    Black-boxing a linear passive sub-diagram (`0 ≤ g`) yields non-negative dissipation
    `0 ≤ g * x * x` (single `SecondLaw` passive predicate). -/
theorem blackbox_preserves_passivity (g x : ℚ) (hg : 0 ≤ g) :
    0 ≤ blackboxPower g x := by
  unfold blackboxPower
  have hSq : 0 ≤ x * x := mul_self_nonneg x
  have hMul : 0 ≤ g * (x * x) := mul_nonneg hg hSq
  linarith [show g * x * x = g * (x * x) by ring]

/-- **fold_blackbox.parallel_functor_law**:
    Law L-C (Baez-Fong parallel functoriality): black-boxing the parallel sum `g1 + g2`
    equals the sum of black-boxed powers and preserves passivity when `0 ≤ g1`, `0 ≤ g2`. -/
theorem blackbox_parallel_functor_law (g1 g2 x : ℚ) (h1 : 0 ≤ g1) (h2 : 0 ≤ g2) :
    blackboxPower (g1 + g2) x = blackboxPower g1 x + blackboxPower g2 x ∧
    0 ≤ blackboxPower (g1 + g2) x := by
  refine ⟨by unfold blackboxPower; ring, blackbox_preserves_passivity (g1 + g2) x (by linarith)⟩

/-- **fold_blackbox.series_functor_law**:
    Law L-C (Baez-Fong series functoriality + typed non-passive refusal): series resistance
    composition commutes with black-boxing, and `g < 0` at `x ≠ 0` is refused (`g * x^2 < 0`). -/
theorem blackbox_series_functor_law (r1 r2 j g x : ℚ) (hg : g < 0) (hx : x ≠ 0) :
    blackboxPower (r1 + r2) j = blackboxPower r1 j + blackboxPower r2 j ∧
    blackboxPower g x < 0 := by
  refine ⟨by unfold blackboxPower; ring, ?_⟩
  unfold blackboxPower
  have hSq : 0 < x * x := mul_self_pos.mpr hx
  have hNeg : g * (x * x) < 0 := mul_neg_of_neg_of_pos hg hSq
  linarith [show g * x * x = g * (x * x) by ring]

end UMST.AdaptiveFoldBlackboxFunctor
