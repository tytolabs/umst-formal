-- SPDX-FileCopyrightText: 2026 Santhosh Shyamsundar and Santosh Prabhu Shenbagamoorthy
-- SPDX-License-Identifier: Apache-2.0
/-
  UMST-Formal: UMST/GateSoundnessBounds.lean

  The three bounds the gate-soundness monitor of umst-adk reads (FORMAL-GATE-SOUNDNESS-BOUNDS; design
  `workspace/docs/blueprints/UMST_GATE_SOUNDNESS_AND_PIPELINE_RELIABILITY_BLUEPRINT.md` section 2), over exact
  rationals and pinned in umst-adk `learning_laws.rs`:

  1. The zero-recurrence bound. A gate with no recurrence over `n` admitted closes rejects, at level `α`, every
     recurrence rate `p` with `(1 - p)^n ≤ α`. The root `r = 1 - α^(1/n)` solves `(1 - r)^n = α`; the monitor writes
     an upper rational enclosure `u ≥ r`, and every rate at or above it is rejected: `(1 - u)^n ≤ α` and `u ≤ p ≤ 1`
     give `(1 - p)^n ≤ α` (`zero_recurrence_bound`). The bound `p < u` on every rate the data leave standing is the
     contrapositive, the exact form of the rule of three (Hanley and Lippman-Hand 1983).
  2. The concordance bound. Two labels that are false independently, with probabilities at most `f₁` and `f₂`, are
     both false with probability at most `f₁ f₂` (`concordance_bound`, independence stated as `j = a b`).
  3. Ville's inequality over a finite horizon, in the discrete form the monitor uses. The monitor multiplies its
     e-process by `g₁` at a recurrence and by `g₀` otherwise; with recurrence probability `p` and
     `p g₁ + (1 - p) g₀ ≤ 1` the process is a nonnegative supermartingale. `cross c p g₀ g₁ T m` is the probability
     that the process started at `m` reaches `c` within `T` closes, and `c · cross ≤ m` (`ville_finite_horizon`); at
     `m = 1` and `c = 1/α` the probability of ever reaching `1/α` is at most `α` (`ville_level`; J. Ville, Étude
     critique de la notion de collectif, 1939). The monitor's likelihood-ratio factors `g₁ = q/ε`, `g₀ = (1-q)/(1-ε)`
     average to one at the tolerance `ε` and satisfy the hypothesis at every `p ≤ ε` when `g₀ ≤ g₁`
     (`likelihood_ratio_supermartingale`).

  Zero `axiom`, zero `sorry`.
-/

import Mathlib.Tactic

namespace UMST.GateSoundness

/-- Law 1: every recurrence rate at or above the upper enclosure `u` of `1 - α^(1/n)` is rejected at level `α`. -/
theorem zero_recurrence_bound (n : ℕ) (α u p : ℚ) (hup : u ≤ p) (hp : p ≤ 1) (hu : (1 - u) ^ n ≤ α) :
    (1 - p) ^ n ≤ α :=
  le_trans (pow_le_pow_left₀ (by linarith) (by linarith) n) hu

/-- Law 2: two independent labels false with probabilities at most `f₁` and `f₂` are both false with probability at
most `f₁ f₂`. -/
theorem concordance_bound (a b f₁ f₂ j : ℚ) (ha : 0 ≤ a) (haf : a ≤ f₁) (hb : 0 ≤ b) (hbf : b ≤ f₂)
    (hj : j = a * b) : j ≤ f₁ * f₂ := by
  rw [hj]
  exact mul_le_mul haf hbf hb (le_trans ha haf)

/-- The probability that the e-process started at `m`, multiplied by `g₁` at a recurrence (probability `p`) and by
`g₀` otherwise, reaches `c` within `T` closes. -/
def cross (c p g₀ g₁ : ℚ) : ℕ → ℚ → ℚ
  | 0, m => if c ≤ m then 1 else 0
  | T + 1, m => if c ≤ m then 1 else p * cross c p g₀ g₁ T (m * g₁) + (1 - p) * cross c p g₀ g₁ T (m * g₀)

/-- Law 3: Ville's inequality over a finite horizon for the monitor's supermartingale. -/
theorem ville_finite_horizon (c p g₀ g₁ : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hg₀ : 0 ≤ g₀) (hg₁ : 0 ≤ g₁)
    (hsuper : p * g₁ + (1 - p) * g₀ ≤ 1) : ∀ (T : ℕ) (m : ℚ), 0 ≤ m → c * cross c p g₀ g₁ T m ≤ m := by
  intro T
  induction T with
  | zero =>
    intro m hm
    simp only [cross]
    split_ifs with h
    · linarith
    · linarith
  | succ T ih =>
    intro m hm
    simp only [cross]
    split_ifs with h
    · linarith
    · have h₁ := ih (m * g₁) (mul_nonneg hm hg₁)
      have h₀ := ih (m * g₀) (mul_nonneg hm hg₀)
      have hq : 0 ≤ 1 - p := by linarith
      calc c * (p * cross c p g₀ g₁ T (m * g₁) + (1 - p) * cross c p g₀ g₁ T (m * g₀))
          = p * (c * cross c p g₀ g₁ T (m * g₁)) + (1 - p) * (c * cross c p g₀ g₁ T (m * g₀)) := by ring
        _ ≤ p * (m * g₁) + (1 - p) * (m * g₀) :=
            add_le_add (mul_le_mul_of_nonneg_left h₁ hp0) (mul_le_mul_of_nonneg_left h₀ hq)
        _ = m * (p * g₁ + (1 - p) * g₀) := by ring
        _ ≤ m * 1 := mul_le_mul_of_nonneg_left hsuper hm
        _ = m := mul_one m

/-- Law 3 at the monitor's level: started at `1`, the e-process reaches `1/α` within any horizon with probability at
most `α` (the threshold `c` with `c α = 1`). -/
theorem ville_level (α c p g₀ g₁ : ℚ) (hα : 0 ≤ α) (hc : c * α = 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hg₀ : 0 ≤ g₀)
    (hg₁ : 0 ≤ g₁) (hsuper : p * g₁ + (1 - p) * g₀ ≤ 1) (T : ℕ) : cross c p g₀ g₁ T 1 ≤ α := by
  have h := ville_finite_horizon c p g₀ g₁ hp0 hp1 hg₀ hg₁ hsuper T 1 zero_le_one
  calc cross c p g₀ g₁ T 1 = (c * α) * cross c p g₀ g₁ T 1 := by rw [hc, one_mul]
    _ = α * (c * cross c p g₀ g₁ T 1) := by ring
    _ ≤ α * 1 := mul_le_mul_of_nonneg_left h hα
    _ = α := mul_one α

/-- Law 3, its hypothesis at the monitor's factors: factors averaging to one at the tolerance `ε`, with `g₀ ≤ g₁`, give
a supermartingale at every recurrence probability `p ≤ ε`. -/
theorem likelihood_ratio_supermartingale (ε p g₀ g₁ : ℚ) (hpε : p ≤ ε) (hg : g₀ ≤ g₁)
    (havg : ε * g₁ + (1 - ε) * g₀ = 1) : p * g₁ + (1 - p) * g₀ ≤ 1 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hpε) (sub_nonneg.mpr hg)]

end UMST.GateSoundness
