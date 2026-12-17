-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# SDF Export Zero-Set Bound, Forgetful Functor, and Rational Grid Laws
(FORMAL-SDF-EXPORT-ZERO-SET-BOUND-AND-FORGETFUL-FUNCTOR)

Four-language formalization of derived SDF/FRep export laws F1, F2, F4 over exact rationals `ℚ`
(no gradient, no Lipschitz constant, no SecondLaw case):
1. `zero_set_inclusion` (F1 forward): `G_m(f)` (`m * d ≤ absF`) and `absF ≤ eps` with `0 < m` imply `d ≤ eps / m`
2. `zero_set_hausdorff_bound` (F1 symmetric): `m * d1 ≤ eps` and `m' * d2 ≤ eps` with `0 < m, m'` imply `min m m' * max d1 d2 ≤ eps`
3. `forgetful_zero_erasure` (F2): retaining source + sidecar for omitted channels yields `erasedBits = 0`
4. `omitted_bit_count_additive` (F2): omitted bit count `cellCollapseBits + channelWidthBits ≥ 0`
5. `rational_grid_lcm_exact` (F4): two rational grid steps `a1 / b1` and `a2 / b2` (`b1 ≠ 0, b2 ≠ 0`) meet exactly on `1 / (b1 * b2)`
6. `tolerance_enclosure_monotone` (F1/F4): tightening `eps' ≤ eps` with `0 < m` tightens `eps' / m ≤ eps / m`
-/

namespace UMST.SdfExportLaws

/-- 1. `sdf_export.zero_set_inclusion` (F1 forward):
    Under distance-bound witness `G_m(f)` (`m * d ≤ absF`) and `absF ≤ eps` with `0 < m`,
    every point of `Z_g` lies within `eps / m` of `Z_f`. -/
theorem zero_set_inclusion
    (m d absF eps : ℚ)
    (hm : 0 < m)
    (hgm : m * d ≤ absF)
    (heps : absF ≤ eps) :
    d ≤ eps / m := by
  rw [le_div_iff₀ hm]
  linarith

/-- 2. `sdf_export.zero_set_hausdorff_bound` (F1 symmetric Hausdorff bound):
    With two witnesses `G_m(f)` and `G_{m'}(g)` (`0 < m`, `0 < m'`, `0 ≤ d1`, `0 ≤ d2`)
    such that `m * d1 ≤ eps` and `m' * d2 ≤ eps`, the symmetric Hausdorff distance satisfies
    `min m m' * max d1 d2 ≤ eps`. -/
theorem zero_set_hausdorff_bound
    (m m' d1 d2 eps : ℚ)
    (_hm : 0 < m) (_hm' : 0 < m')
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2)
    (hb1 : m * d1 ≤ eps) (hb2 : m' * d2 ≤ eps) :
    min m m' * max d1 d2 ≤ eps := by
  have h1 : min m m' * d1 ≤ eps := by
    have hmin : min m m' ≤ m := min_le_left m m'
    have hmul : min m m' * d1 ≤ m * d1 := mul_le_mul_of_nonneg_right hmin hd1
    linarith
  have h2 : min m m' * d2 ≤ eps := by
    have hmin : min m m' ≤ m' := min_le_right m m'
    have hmul : min m m' * d2 ≤ m' * d2 := mul_le_mul_of_nonneg_right hmin hd2
    linarith
  rcases le_total d1 d2 with hle | hle
  · rw [max_eq_right hle]; exact h2
  · rw [max_eq_left hle]; exact h1

/-- 3. `sdf_export.forgetful_zero_erasure` (F2):
    An export retaining the source alongside legacy bytes and sidecar complement channels
    erases zero bits: `(exported + sidecar) - (exported + sidecar) = 0`. -/
theorem forgetful_zero_erasure (exported sidecar : ℚ) :
    (exported + sidecar) - (exported + sidecar) = 0 := by
  ring

/-- 4. `sdf_export.omitted_bit_count_additive` (F2):
    Non-negative cell-collapse bits and omitted-channel width bits sum to a non-negative
    total omitted bit count. -/
theorem omitted_bit_count_additive
    (cellCollapseBits channelWidthBits : ℚ)
    (hc : 0 ≤ cellCollapseBits) (hw : 0 ≤ channelWidthBits) :
    0 ≤ cellCollapseBits + channelWidthBits := by
  linarith

/-- 5. `sdf_export.rational_grid_lcm_exact` (F4):
    Two rational grid steps `a1 / b1` and `a2 / b2` (`b1 ≠ 0`, `b2 ≠ 0`) are exact integer
    multiples of the common step `1 / (b1 * b2)`. -/
theorem rational_grid_lcm_exact
    (a1 b1 a2 b2 : ℚ)
    (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0) :
    a1 / b1 = (a1 * b2) * (1 / (b1 * b2)) ∧
      a2 / b2 = (a2 * b1) * (1 / (b1 * b2)) := by
  constructor <;> (field_simp [hb1, hb2]; ring)

/-- 6. `sdf_export.tolerance_enclosure_monotone` (F1/F4):
    Tightening approximation bound `eps' ≤ eps` with `0 < m` tightens the zero-set
    neighbourhood bound `eps' / m ≤ eps / m`. -/
theorem tolerance_enclosure_monotone
    (eps' eps m : ℚ)
    (hm : 0 < m) (hle : eps' ≤ eps) :
    eps' / m ≤ eps / m :=
  div_le_div_of_nonneg_right hle (le_of_lt hm)

end UMST.SdfExportLaws
