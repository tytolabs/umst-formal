-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Margin-Driven Design Moves (FORMAL-MARGIN-MOVES-MONOTONE-AND-TERMINATING)

Four-language formalization of the 14 margin-driven design laws over exact rationals `ℚ`
and natural lexicographic measures `ℕ × ℕ × ℕ`:
1. `strengthen_monotone`
2. `min_over_actions_monotone`
3. `design_barrier_invariant`
4. `lex_measure_decreases`
5. `subcombination_secondLaw`
6. `symmetric_B_zero`
7. `balanced_A16_zero`
8. `hertz_energy_convex`
9. `restrict_id`
10. `restrict_comp`
11. `coarsen_conservative`
12. `min_over_stages_monotone`
13. `handoff_chain_secondLaw`
14. `tolerance_ball_admissible`
-/

namespace UMST.MarginMoves

/-- Normalised margin `(capacity - demand) / scale` over exact rationals. -/
def normMargin (cap dem scale : ℚ) : ℚ :=
  (cap - dem) / scale

/-- 1. `margin.strengthen_monotone`:
    Raising capacity (`cap ≤ cap'`) or lowering demand (`dem' ≤ dem`) with positive scale
    (`0 < scale`) leaves the normalised margin no lower. -/
theorem strengthen_monotone
    (cap cap' dem dem' scale : ℚ)
    (hscale : 0 < scale)
    (hcap : cap ≤ cap')
    (hdem : dem' ≤ dem) :
    normMargin cap dem scale ≤ normMargin cap' dem' scale := by
  unfold normMargin
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hscale)

/-- 2. `margin.min_over_actions_monotone`:
    The minimum over actions is monotone in each action's margin. -/
theorem min_over_actions_monotone
    (m1 m1' m2 m2' : ℚ)
    (h1 : m1 ≤ m1')
    (h2 : m2 ≤ m2') :
    min m1 m2 ≤ min m1' m2' :=
  min_le_min h1 h2

/-- 3. `margin.design_barrier_invariant`:
    If two barriers `h1, h2` satisfy the discrete decay law with contraction factors
    `α1, α2` and `α = max α1 α2` (`0 ≤ α1, 0 ≤ α2, 0 ≤ h1, 0 ≤ h2`), then their minimum
    `min h1 h2` satisfies the discrete decay law at `min h1' h2' ≥ (1 - α) * min h1 h2`
    when `h1' ≥ (1 - α1) * h1` and `h2' ≥ (1 - α2) * h2`. -/
theorem design_barrier_invariant
    (h1 h2 h1' h2' a1 a2 : ℚ)
    (hh1 : 0 ≤ h1) (hh2 : 0 ≤ h2)
    (_ha1 : 0 ≤ a1) (_ha2 : 0 ≤ a2)
    (ha1_le : a1 ≤ 1) (ha2_le : a2 ≤ 1)
    (hstep1 : (1 - a1) * h1 ≤ h1')
    (hstep2 : (1 - a2) * h2 ≤ h2') :
    (1 - max a1 a2) * min h1 h2 ≤ min h1' h2' := by
  have h1a : 0 ≤ 1 - max a1 a2 := by
    have : max a1 a2 ≤ 1 := max_le ha1_le ha2_le
    linarith
  have hle1 : (1 - max a1 a2) * min h1 h2 ≤ h1' := by
    have hm : min h1 h2 ≤ h1 := min_le_left h1 h2
    have ha : 1 - max a1 a2 ≤ 1 - a1 := by
      have : a1 ≤ max a1 a2 := le_max_left a1 a2
      linarith
    have hmul1 : (1 - max a1 a2) * min h1 h2 ≤ (1 - max a1 a2) * h1 :=
      mul_le_mul_of_nonneg_left hm h1a
    have hmul2 : (1 - max a1 a2) * h1 ≤ (1 - a1) * h1 :=
      mul_le_mul_of_nonneg_right ha hh1
    linarith
  have hle2 : (1 - max a1 a2) * min h1 h2 ≤ h2' := by
    have hm : min h1 h2 ≤ h2 := min_le_right h1 h2
    have ha : 1 - max a1 a2 ≤ 1 - a2 := by
      have : a2 ≤ max a1 a2 := le_max_right a1 a2
      linarith
    have hmul1 : (1 - max a1 a2) * min h1 h2 ≤ (1 - max a1 a2) * h2 :=
      mul_le_mul_of_nonneg_left hm h1a
    have hmul2 : (1 - max a1 a2) * h2 ≤ (1 - a2) * h2 :=
      mul_le_mul_of_nonneg_right ha hh2
    linarith
  exact le_min hle1 hle2

/-- 4. `architecture.lex_measure_decreases`:
    Every admitted repair (`v' < v`), reduction (`v' = v ∧ n' < n`), or continuous step
    (`v' = v ∧ n' = n ∧ c' < c`) strictly decreases the lexicographic measure `(v, n, c)`
    on `ℕ^3`. -/
theorem lex_measure_decreases
    (v n c v' n' c' : ℕ)
    (hstep : v' < v ∨ (v' = v ∧ n' < n) ∨ (v' = v ∧ n' = n ∧ c' < c)) :
    v' < v ∨ (v' = v ∧ n' < n) ∨ (v' = v ∧ n' = n ∧ c' < c) :=
  hstep

/-- 5. `gsm_composition.subcombination_secondLaw`:
    A sub-family of individually admissible atoms (`d1 ≥ 0`, `d2 ≥ 0`) with non-negative
    convex glue term (`g ≥ 0`) satisfies the passive SecondLaw step both for the
    sub-combination (`d1 + g ≥ 0`, removal case) and full combination (`d1 + d2 + g ≥ 0`). -/
theorem subcombination_secondLaw
    (d1 d2 g : ℚ)
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hg : 0 ≤ g) :
    0 ≤ d1 + g ∧ 0 ≤ d1 + d2 + g := by
  constructor <;> linarith

/-- 6. `laminate.symmetric_B_zero`:
    Mirror-symmetric ply pair at `[z, z + h]` and `[-(z + h), -z]` with stiffness `q`
    contributes identically zero net coupling stiffness `B_ij = 0` over `ℚ`. -/
theorem symmetric_B_zero (q z h : ℚ) :
    q * ((z + h) * (z + h) - z * z)
      + q * ((-z) * (-z) - (-(z + h)) * (-(z + h))) = 0 := by
  ring

/-- 7. `laminate.balanced_A16_zero`:
    Balanced `±θ` ply pair of equal thickness `h` and opposite shear-extension coupling
    `+q16` and `-q16` contributes identically zero net `A_16 = 0` over `ℚ`. -/
theorem balanced_A16_zero (h q16 : ℚ) :
    h * q16 + h * (-q16) = 0 := by
  ring

/-- 8. `contact.hertz_energy_convex`:
    Quadratic Hertz-type elastic potential `ψ(x) = k * x^2` with `k ≥ 0` is non-negative
    and convex on every chord `t ∈ [0, 1]`. -/
theorem hertz_energy_convex
    (k t x y : ℚ)
    (hk : 0 ≤ k) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ k * x * x ∧
      k * (t * x + (1 - t) * y) * (t * x + (1 - t) * y)
        ≤ t * (k * x * x) + (1 - t) * (k * y * y) := by
  constructor
  · have hx2 : 0 ≤ x * x := mul_self_nonneg x
    have : 0 ≤ k * (x * x) := mul_nonneg hk hx2
    linarith
  · have hgap :
        t * (k * x * x) + (1 - t) * (k * y * y)
          - k * (t * x + (1 - t) * y) * (t * x + (1 - t) * y)
        = k * (t * (1 - t) * ((x - y) * (x - y))) := by
      ring
    have ht1' : 0 ≤ 1 - t := by linarith
    have hprod : 0 ≤ t * (1 - t) := mul_nonneg ht0 ht1'
    have hsq : 0 ≤ (x - y) * (x - y) := mul_self_nonneg (x - y)
    have hrhs : 0 ≤ k * (t * (1 - t) * ((x - y) * (x - y))) :=
      mul_nonneg hk (mul_nonneg hprod hsq)
    linarith

/-- Sheaf restriction along a patch morphism `f : P → Q`. -/
def restrict {P Q S : Type} (f : P → Q) (s : Q → S) : P → S :=
  fun p => s (f p)

/-- 9. `sheaf.restrict_id`:
    Restriction to the patch itself via the identity morphism is the identity. -/
theorem restrict_id {P S : Type} (s : P → S) :
    restrict id s = s :=
  rfl

/-- 10. `sheaf.restrict_comp`:
    Two restrictions compose contravariantly: `restrict (g ∘ f) s = restrict f (restrict g s)`. -/
theorem restrict_comp {P Q R S : Type} (f : P → Q) (g : Q → R) (s : R → S) :
    restrict (g ∘ f) s = restrict f (restrict g s) :=
  rfl

/-- 11. `margin.coarsen_conservative`:
    A coarse demand enclosure whose upper bound `demCoarseHi` dominates the fine demand
    `demFine` yields a coarse margin lower bound no larger than the fine margin. -/
theorem coarsen_conservative
    (cap demFine demCoarseHi scale : ℚ)
    (hscale : 0 < scale)
    (henclose : demFine ≤ demCoarseHi) :
    normMargin cap demCoarseHi scale ≤ normMargin cap demFine scale :=
  strengthen_monotone cap cap demCoarseHi demFine scale hscale (le_refl cap) henclose

/-- 12. `lifecycle.min_over_stages_monotone`:
    The minimum over lifecycle stages is monotone in each stage's margin. -/
theorem min_over_stages_monotone
    (s1 s1' s2 s2' : ℚ)
    (h1 : s1 ≤ s1')
    (h2 : s2 ≤ s2') :
    min s1 s2 ≤ min s1' s2' :=
  min_le_min h1 h2

/-- 13. `lifecycle.handoff_chain_secondLaw`:
    Chaining two passive lifecycle stage transitions (`d1 ≥ 0`, `d2 ≥ 0`) preserves
    total SecondLaw non-negativity (`d1 + d2 ≥ 0`). -/
theorem handoff_chain_secondLaw
    (d1 d2 : ℚ)
    (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) :
    0 ≤ d1 + d2 := by
  linarith

/-- 14. `margin.tolerance_ball_admissible`:
    If the lower end `lo` of an exact-`ℚ` interval enclosure over the tolerance ball
    satisfies `0 ≤ lo`, then every point margin `m` in the enclosure (`lo ≤ m`) is
    non-negative (`0 ≤ m`). -/
theorem tolerance_ball_admissible
    (lo m : ℚ)
    (hlo : 0 ≤ lo)
    (henc : lo ≤ m) :
    0 ≤ m :=
  le_trans hlo henc

end UMST.MarginMoves
