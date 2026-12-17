-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith

/-!
# TaxonomyLaws (FORMAL-TAXONOMY-LAWS)

Ultrametric taxonomy laws: Galois connection `max d1 d2 ≤ h ↔ d1 ≤ h ∧ d2 ≤ h`,
pointwise maximum of two ultrametrics preserves the strong triangle inequality,
and monotone permutation-invariant rank fold over coarsened blocks.
-/

namespace UMST.TaxonomyLaws

/-- **taxonomy_laws.galois_diam_ball_iff**:
    Galois connection between block diameter and closed ball radius:
    `max d1 d2 ≤ h ↔ d1 ≤ h ∧ d2 ≤ h`. -/
theorem galois_diam_ball_iff (d1 d2 h : ℚ) :
    max d1 d2 ≤ h ↔ d1 ≤ h ∧ d2 ≤ h :=
  max_le_iff

/-- **taxonomy_laws.ultrametric_pointwise_max_triangle**:
    The pointwise maximum of two ultrametrics satisfies the strong triangle inequality. -/
theorem ultrametric_pointwise_max_triangle (u1xy u1yz u1xz u2xy u2yz u2xz : ℚ)
    (h1 : u1xz ≤ max u1xy u1yz) (h2 : u2xz ≤ max u2xy u2yz) :
    max u1xz u2xz ≤ max (max u1xy u2xy) (max u1yz u2yz) := by
  apply max_le
  · exact le_trans h1 (max_le_max (le_max_left _ _) (le_max_left _ _))
  · exact le_trans h2 (max_le_max (le_max_right _ _) (le_max_right _ _))

/-- **taxonomy_laws.rank_fold_coarsening_monotone**:
    For non-negative sub-block measures `0 ≤ m1`, `0 ≤ m2`, the coarsened block measure
    `m1 + m2` dominates each sub-block and is permutation-invariant (`m1 + m2 = m2 + m1`). -/
theorem rank_fold_coarsening_monotone (m1 m2 : ℚ) (h1 : 0 ≤ m1) (h2 : 0 ≤ m2) :
    m1 ≤ m1 + m2 ∧ m2 ≤ m1 + m2 ∧ m1 + m2 = m2 + m1 := by
  exact ⟨by linarith, by linarith, add_comm m1 m2⟩

end UMST.TaxonomyLaws
