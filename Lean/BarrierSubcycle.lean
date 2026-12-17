-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

import Mathlib.Tactic

/-!
  # BarrierSubcycle (`FORMAL-BARRIER-SUBCYCLE`)

  Statement F8 — Bernoulli sub-cycle barrier floor and merged-children minimum
  barrier preservation:
  1. `bernoulli_ineq_q`: for any `x ≥ -1` and `n : ℕ`, `1 + n * x ≤ (1 + x)^n`.
  2. `bernoulli_subcycle_floor`: `n > 0` sub-steps with barrier rate `γ / n`
     (`0 ≤ γ ≤ n`) keep a floor at least `1 - γ`: `1 - γ ≤ (1 - γ / n)^n`.
  3. `bernoulli_half_step_refusal`: refuses `(1 - γ / 2)^2 < 1 - γ` identically.
  4. `min_barrier_nonneg_iff`: the minimum barrier of merged children is non-negative
     iff every child barrier is non-negative.
-/

namespace UMST.BarrierSubcycle

/-- **barrier_subcycle.bernoulli_ineq**:
    Bernoulli's inequality over `ℚ`: for `x ≥ -1` and `n : ℕ`, `1 + n * x ≤ (1 + x)^n`. -/
theorem bernoulli_ineq_q (x : ℚ) (hx : -1 ≤ x) :
    ∀ n : ℕ, 1 + (n : ℚ) * x ≤ (1 + x) ^ n
  | 0 => by simp
  | k + 1 => by
    have ih := bernoulli_ineq_q x hx k
    have h1x : 0 ≤ 1 + x := by linarith
    have hMul : (1 + (k : ℚ) * x) * (1 + x) ≤ (1 + x) ^ k * (1 + x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hSq : 0 ≤ (k : ℚ) * (x * x) := mul_nonneg (Nat.cast_nonneg k) (mul_self_nonneg x)
    have hExp : (1 + x) ^ (k + 1) = (1 + x) ^ k * (1 + x) := pow_succ (1 + x) k
    have hNat : ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := by push_cast; ring
    rw [hExp, hNat]
    nlinarith

/-- **barrier_subcycle.floor**:
    `n > 0` sub-steps with barrier decay rate `γ / n` (`γ ≤ n`) keep a floor at least
    `1 - γ`: `1 - γ ≤ (1 - γ / n)^n`. -/
theorem bernoulli_subcycle_floor (γ : ℚ) (n : ℕ) (hn : 0 < n) (hLe : γ ≤ (n : ℚ)) :
    1 - γ ≤ (1 - γ / (n : ℚ)) ^ n := by
  have hnPos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
  have hnNe : (n : ℚ) ≠ 0 := ne_of_gt hnPos
  have hx : -1 ≤ -(γ / (n : ℚ)) := by
    have hdiv : γ / (n : ℚ) ≤ 1 := (div_le_one hnPos).mpr hLe
    linarith
  have hB := bernoulli_ineq_q (-(γ / (n : ℚ))) hx n
  have hL : 1 + (n : ℚ) * (-(γ / (n : ℚ))) = 1 - γ := by
    field_simp [hnNe]
    ring
  have hR : 1 + -(γ / (n : ℚ)) = 1 - γ / (n : ℚ) := by ring
  rw [hL, hR] at hB
  exact hB

/-- **barrier_subcycle.half_step_refusal**:
    Refuses `(1 - γ / 2)^2 < 1 - γ` for every `γ : ℚ`. -/
theorem bernoulli_half_step_refusal (γ : ℚ) :
    ¬ ((1 - γ / 2) ^ 2 < 1 - γ) := by
  intro hLt
  have hSq : 0 ≤ (γ / 2) ^ 2 := sq_nonneg (γ / 2)
  nlinarith

/-- **barrier_subcycle.min_children_nonneg_iff**:
    The minimum barrier `min b₁ b₂` of merged children is non-negative iff both
    children have non-negative barriers. -/
theorem min_barrier_nonneg_iff (b₁ b₂ : ℚ) :
    0 ≤ min b₁ b₂ ↔ 0 ≤ b₁ ∧ 0 ≤ b₂ :=
  le_min_iff

end UMST.BarrierSubcycle
