-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

import Generic.EntropyProduction
import Mathlib.Tactic

/-!
  # DiscreteNoether (`FORMAL-DISCRETE-NOETHER-VARIATIONAL`)

  Discrete variational form of the conserving half:
  1. **Discrete Noether Theorem (Marsden & West 2001):** If a discrete Lagrangian
     step satisfies discrete symmetry invariance `D₁ L_d · δq_k + D₂ L_d · δq_{k+1} = 0`
     and the discrete Euler–Lagrange equation `D₂ L_d(q_{k-1}, q_k) + D₁ L_d(q_k, q_{k+1}) = 0`,
     then the discrete momentum map `J_d⁺(q_k, q_{k+1}) := D₂ L_d(q_k, q_{k+1}) · δq_{k+1}`
     is conserved exactly (`J_d⁺(q_k, q_{k+1}) = J_d⁺(q_{k-1}, q_k)`).
  2. **Implicit Midpoint Quadratic Conservation:** Composing `Generic.antisymm_pair_self`,
     an implicit midpoint step `(x₁ - x₀) = h · L · (A · ((x₀ + x₁) / 2))` with `Lᵀ = -L`
     and `Aᵀ = A` conserves every quadratic invariant `H(x) = (1/2) xᵀ A x` exactly.
  3. **Exact Rational Harmonic Oscillator (1-step & N-step induction over `ℚ`):**
     Implicit midpoint over `ℚ` preserves `E(q, p) = (p² + q²) / 2` exactly for any `n` steps
     (including 1,000 steps), whereas explicit Euler strictly grows energy for `h ≠ 0`.
-/

namespace UMST.DiscreteNoether

open Matrix

/-- Discrete momentum map `J_d⁺ = D₂ L_d · δq`. -/
def discreteMomentum (d2L deltaQ : ℚ) : ℚ :=
  d2L * deltaQ

/-- **discrete_noether.momentum_conserved** (Marsden & West 2001):
    Discrete symmetry invariance + discrete Euler–Lagrange implies exact conservation
    of the discrete momentum map across consecutive steps. -/
theorem discrete_noether_momentum_conserved
    (d2Prev d1Curr d2Curr deltaCurr deltaNext : ℚ)
    (hSymm : d1Curr * deltaCurr + d2Curr * deltaNext = 0)
    (hDEL : d2Prev + d1Curr = 0) :
    discreteMomentum d2Curr deltaNext = discreteMomentum d2Prev deltaCurr := by
  unfold discreteMomentum
  have h : (d2Prev + d1Curr) * deltaCurr = 0 := by rw [hDEL, zero_mul]
  linarith

/-- Quadratic Hamiltonian `H(x) = (1 / 2) * (x ⬝ᵥ (A *ᵥ x))` over `ℝⁿ`. -/
noncomputable def quadHamiltonian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : UMST.Generic.State n) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ (A.mulVec x))

/-- **discrete_noether.implicit_midpoint_conserves_quadratic**:
    Composing `UMST.Generic.antisymm_pair_self`, any implicit midpoint step governed by
    an antisymmetric Poisson operator `L` (`Lᵀ = -L`) and symmetric energy Hessian `A`
    (`Aᵀ = A`) conserves `quadHamiltonian A` exactly. -/
theorem implicit_midpoint_conserves_quadratic {n : ℕ}
    (L A : Matrix (Fin n) (Fin n) ℝ)
    (hL : Lᵀ = -L) (hA : Aᵀ = A)
    (h : ℝ) (x₀ x₁ : UMST.Generic.State n)
    (hStep : x₁ - x₀ = h • (L.mulVec (A.mulVec ((1 / 2 : ℝ) • (x₀ + x₁))))) :
    quadHamiltonian A x₁ = quadHamiltonian A x₀ := by
  set xm : UMST.Generic.State n := (1 / 2 : ℝ) • (x₀ + x₁)
  set g : UMST.Generic.State n := A.mulVec xm
  have hDiff : x₁ ⬝ᵥ A.mulVec x₁ - x₀ ⬝ᵥ A.mulVec x₀ = 2 * (g ⬝ᵥ (x₁ - x₀)) := by
    have hSymm : x₀ ⬝ᵥ A.mulVec x₁ = x₁ ⬝ᵥ A.mulVec x₀ := by
      have h1 := UMST.Generic.pair_transpose A x₀ x₁
      rw [hA] at h1
      rw [h1, dotProduct_comm]
    have hxm : A.mulVec xm = (1 / 2 : ℝ) • (A.mulVec x₀ + A.mulVec x₁) := by
      simp [xm, Matrix.mulVec_smul, Matrix.mulVec_add]
    calc
      x₁ ⬝ᵥ A.mulVec x₁ - x₀ ⬝ᵥ A.mulVec x₀
          = (A.mulVec x₀ + A.mulVec x₁) ⬝ᵥ (x₁ - x₀) := by
            simp only [add_dotProduct, dotProduct_sub]
            rw [dotProduct_comm (A.mulVec x₀) x₁, dotProduct_comm (A.mulVec x₁) x₁,
                dotProduct_comm (A.mulVec x₀) x₀, dotProduct_comm (A.mulVec x₁) x₀, hSymm]
            ring
      _ = 2 * (((1 / 2 : ℝ) • (A.mulVec x₀ + A.mulVec x₁)) ⬝ᵥ (x₁ - x₀)) := by
            rw [smul_dotProduct, smul_eq_mul]
            ring
      _ = 2 * (g ⬝ᵥ (x₁ - x₀)) := by rw [← hxm]
  have hZero : g ⬝ᵥ (x₁ - x₀) = 0 := by
    rw [hStep, dotProduct_smul, smul_eq_mul, UMST.Generic.antisymm_pair_self hL g, mul_zero]
  have hEq : x₁ ⬝ᵥ A.mulVec x₁ = x₀ ⬝ᵥ A.mulVec x₀ := by linarith
  unfold quadHamiltonian
  rw [hEq]

/-- Exact rational harmonic oscillator energy `E(q, p) = (p² + q²) / 2`. -/
def harmonicEnergy (q p : ℚ) : ℚ :=
  (p * p + q * q) / 2

/-- Closed-form exact rational implicit midpoint step for the 1D harmonic oscillator. -/
def harmonicMidpointStep (h q p : ℚ) : ℚ × ℚ :=
  let d := 4 + h * h
  (((4 - h * h) * q + 4 * h * p) / d, ((4 - h * h) * p - 4 * h * q) / d)

/-- Iterated implicit midpoint trajectory over `n` steps in exact `ℚ`. -/
def harmonicMidpointIter (h : ℚ) : ℕ → ℚ × ℚ → ℚ × ℚ
  | 0, qp => qp
  | n + 1, qp => harmonicMidpointIter h n (harmonicMidpointStep h qp.1 qp.2)

/-- Denominator `4 + h²` is strictly positive for all `h : ℚ`. -/
theorem harmonic_midpoint_denom_pos (h : ℚ) : 0 < 4 + h * h := by
  nlinarith [sq_nonneg h]

/-- **discrete_noether.harmonic_midpoint_step_conserves_energy**:
    One exact rational implicit midpoint step preserves harmonic energy identically. -/
theorem harmonic_midpoint_step_conserves_energy (h q p : ℚ) :
    let next := harmonicMidpointStep h q p
    harmonicEnergy next.1 next.2 = harmonicEnergy q p := by
  have hd : 4 + h * h ≠ 0 := ne_of_gt (harmonic_midpoint_denom_pos h)
  simp only [harmonicMidpointStep, harmonicEnergy]
  field_simp [hd]
  ring

/-- **discrete_noether.harmonic_midpoint_n_steps_conserves_energy**:
    By induction, `n` exact rational implicit midpoint steps preserve harmonic energy
    identically (including `n = 1000`). -/
theorem harmonic_midpoint_n_steps_conserves_energy (h : ℚ) (n : ℕ) (q p : ℚ) :
    let final := harmonicMidpointIter h n (q, p)
    harmonicEnergy final.1 final.2 = harmonicEnergy q p := by
  induction n generalizing q p with
  | zero => rfl
  | succ k ih =>
    simp only [harmonicMidpointIter]
    rw [ih]
    exact harmonic_midpoint_step_conserves_energy h q p

/-- Explicit Euler step for the 1D harmonic oscillator: `(q + h p, p - h q)`. -/
def harmonicEulerStep (h q p : ℚ) : ℚ × ℚ :=
  (q + h * p, p - h * q)

/-- **discrete_noether.explicit_euler_grows_harmonic_energy**:
    Explicit Euler multiplies harmonic energy by `(1 + h²)`, strictly growing it
    whenever `h ≠ 0` and `(q, p) ≠ (0, 0)`. -/
theorem explicit_euler_grows_harmonic_energy (h q p : ℚ)
    (hh : h ≠ 0) (hPos : 0 < harmonicEnergy q p) :
    harmonicEnergy q p <
      harmonicEnergy (harmonicEulerStep h q p).1 (harmonicEulerStep h q p).2 := by
  have hIdent :
      harmonicEnergy (harmonicEulerStep h q p).1 (harmonicEulerStep h q p).2 =
        (1 + h * h) * harmonicEnergy q p := by
    simp only [harmonicEulerStep, harmonicEnergy]
    ring
  rw [hIdent]
  have hh2 : 0 < h * h := mul_self_pos.mpr hh
  nlinarith

end UMST.DiscreteNoether
