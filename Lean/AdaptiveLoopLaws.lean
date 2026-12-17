-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

import UnfoldOpenSystemCategory
import Mathlib.Tactic

/-!
  # AdaptiveLoopLaws (`ADAPTIVE-LOOP-LAWS`)

  Four-language proofs of Laws L-E, L-G, and L-H (composing
  `UnfoldOpenSystemCategory.stepAdmissible`, introducing no new second law):
  1. **Law L-E (`adaptive_loop_second_law`):** A closed adaptive loop step whose
     open-system supply is non-positive (`supply ≤ 0`) is non-increasing in storage
     (`v1 ≤ v0`, a `SecondLaw` passive step).
  2. **Law L-G (`adaptive_gain_bounded`):** A gain-bounded error update
     `0 ≤ e1 ≤ rho * e0` with `0 ≤ rho ≤ 1` and `0 ≤ e0` keeps error non-increasing
     (`e1 ≤ e0`).
  3. **Law L-H (`adaptive_contraction_n_steps`):** Iterating a contraction with
     factor `0 ≤ rho ≤ 1` for `n` steps satisfies `rho^n * e0 ≤ e0` and `0 ≤ rho^n * e0`.
-/

namespace UMST.AdaptiveLoopLaws

/-- **adaptive_loop.law_e_second_law**:
    Composing `UnfoldOpenSystemCategory.stepAdmissible`: when an adaptive loop step
    has non-positive external supply (`st.supply ≤ 0`), its storage is non-increasing. -/
theorem adaptive_loop_second_law (st : UMST.UnfoldOpenSystemCategory.OpenStep)
    (hAdm : UMST.UnfoldOpenSystemCategory.stepAdmissible st)
    (hClosed : st.supply ≤ 0) :
    st.v1 ≤ st.v0 := by
  unfold UMST.UnfoldOpenSystemCategory.stepAdmissible at hAdm
  linarith

/-- **adaptive_loop.law_g_gain_bounded**:
    A gain-bounded adaptive update with `0 ≤ rho ≤ 1` and `0 ≤ e0` keeps error
    non-increasing (`e1 ≤ e0`). -/
theorem adaptive_gain_bounded (rho e0 e1 : ℚ)
    (_hRho0 : 0 ≤ rho) (hRho1 : rho ≤ 1) (he0 : 0 ≤ e0)
    (hBound : e1 ≤ rho * e0) :
    e1 ≤ e0 := by
  have h1 : rho * e0 ≤ 1 * e0 := mul_le_mul_of_nonneg_right hRho1 he0
  linarith

/-- **adaptive_loop.law_h_contraction_n_steps**:
    By induction over `n` adaptive steps with contraction factor `0 ≤ rho ≤ 1` and
    initial error `0 ≤ e0`, `0 ≤ rho^n * e0 ≤ e0`. -/
theorem adaptive_contraction_n_steps (rho e0 : ℚ) (n : ℕ)
    (hRho0 : 0 ≤ rho) (hRho1 : rho ≤ 1) (he0 : 0 ≤ e0) :
    0 ≤ rho ^ n * e0 ∧ rho ^ n * e0 ≤ e0 := by
  have hp0 : 0 ≤ rho ^ n := pow_nonneg hRho0 n
  have hp1 : rho ^ n ≤ 1 := pow_le_one₀ hRho0 hRho1
  constructor
  · exact mul_nonneg hp0 he0
  · calc
      rho ^ n * e0 ≤ 1 * e0 := mul_le_mul_of_nonneg_right hp1 he0
      _ = e0 := one_mul e0

end UMST.AdaptiveLoopLaws
