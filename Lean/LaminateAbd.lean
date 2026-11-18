-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
/-
  UMST-Formal: LaminateAbd.lean (CONTINUUM-PLY-PSI-TWILL-ABD)

  The extension–bending coupling of classical lamination, `B = Σ_k Q̄_k (z_k² − z_{k−1}²) / 2`, vanishes for a stack
  that is symmetric about its midplane. The statement is entry-wise: every entry of `B` is the same sum taken over the
  same entry of each ply's rotated stiffness `Q̄_k`, so one scalar theorem covers all nine. It is stated over any
  commutative ring and twice the coupling, so no division enters: the runtime's binary64 `Laminate::abd` and the exact
  `umst-algebra::laminate_abd` over ℚ are both instances.

  A symmetric stack is its upper half laid from the midplane outward, ply `p` spanning `[z, z + h]`, and the mirror of
  that half below the midplane, the mirror of `p` spanning `[−(z + h), −z]`. An odd stack adds a middle ply spanning
  `[−m, m]`.

  1. `twiceB_pair_cancels`: a ply and its mirror contribute `q ((z+h)² − z²) + q (z² − (z+h)²) = 0`.
  2. `abd_symmetric_B_zero`: the upper half and its mirror cancel for any start `z`, so an even symmetric stack
     (start `0`) has `B = 0`.
  3. `abd_symmetric_odd_B_zero`: with a middle ply of half-thickness `m`, the upper half laid from `m` and its mirror
     cancel, and the middle ply contributes `q (m² − (−m)²) = 0`.

  Second law (the passive route): the laminate's strain energy is `ψ(x) = xᵀ K x / 2` with `x = (ε⁰, κ)` and
  `K = [[A, B], [Bᵀ, D]]`, and no dissipation is stored (φ ≡ 0, convex with φ(0) = 0), so the elastic laminate is a
  `ConvexPhiDissipation.GsmCartridge` with zero potential once ψ is convex. Section `Energy` proves that convexity:

  4. `twicePsi_chord_gap`: for symmetric `K`, `t ψ(x) + (1 − t) ψ(y) − ψ(t x + (1 − t) y) = t (1 − t) ψ(x − y)`
     over any commutative ring (stated for `2ψ = xᵀ K x`, so no division enters).
  5. `abd_chord_convex`: over a linearly ordered field, a symmetric `K` with `xᵀ K x ≥ 0` for every `x` gives the
     chord inequality for `t ∈ [0, 1]`; `twicePsi_zero` gives `ψ(0) = 0`.
  6. `abd_block_symm` and `laminate_psi_chord_convex`: the block matrix `[[A, B], [Bᵀ, D]]` of symmetric `A`, `D` is
     symmetric, so the laminate energy is chord-convex whenever it is positive semi-definite, which the runtime
     (`umst-cartridge-continuum::ply_psi::LaminatePsi::try_new`) checks by a Cholesky factorisation.
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.Order.Field.Basic

namespace UMST.LaminateAbd

/-- One ply of the upper half of a symmetric stack: one entry `q` of its rotated reduced stiffness `Q̄` and its
thickness `h`. -/
structure HalfPly (R : Type _) where
  q : R
  h : R

variable {R : Type _} [CommRing R]

/-- Twice the coupling contribution of the upper half, plies laid outward from `z`: `Σ q ((z + h)² − z²)`. -/
def twiceBUpper : List (HalfPly R) → R → R
  | [], _ => 0
  | p :: ps, z => p.q * ((z + p.h) ^ 2 - z ^ 2) + twiceBUpper ps (z + p.h)

/-- Twice the coupling contribution of the mirrored lower half: the mirror of a ply spanning `[z, z + h]` spans
`[−(z + h), −z]`, so its term is `q ((−z)² − (−(z + h))²)`. -/
def twiceBLower : List (HalfPly R) → R → R
  | [], _ => 0
  | p :: ps, z => p.q * ((-z) ^ 2 - (-(z + p.h)) ^ 2) + twiceBLower ps (z + p.h)

/-- A ply and its mirror about the midplane cancel. -/
theorem twiceB_pair_cancels (p : HalfPly R) (z : R) :
    p.q * ((z + p.h) ^ 2 - z ^ 2) + p.q * ((-z) ^ 2 - (-(z + p.h)) ^ 2) = 0 := by
  ring

/-- The upper half of a symmetric stack and its mirror cancel from any start `z`; from the midplane (`z = 0`) this is
`B = 0` for an even symmetric stack. -/
theorem abd_symmetric_B_zero (half : List (HalfPly R)) (z : R) :
    twiceBUpper half z + twiceBLower half z = 0 := by
  induction half generalizing z with
  | nil => simp [twiceBUpper, twiceBLower]
  | cons p ps ih =>
    simp only [twiceBUpper, twiceBLower]
    calc
      p.q * ((z + p.h) ^ 2 - z ^ 2) + twiceBUpper ps (z + p.h) +
          (p.q * ((-z) ^ 2 - (-(z + p.h)) ^ 2) + twiceBLower ps (z + p.h))
          = (p.q * ((z + p.h) ^ 2 - z ^ 2) + p.q * ((-z) ^ 2 - (-(z + p.h)) ^ 2)) +
              (twiceBUpper ps (z + p.h) + twiceBLower ps (z + p.h)) := by ring
      _ = 0 := by rw [twiceB_pair_cancels, ih, add_zero]

/-- An odd symmetric stack: a middle ply of half-thickness `m` spanning `[−m, m]`, with the upper half laid from `m`
and its mirror below `−m`, has `B = 0`. -/
theorem abd_symmetric_odd_B_zero (half : List (HalfPly R)) (qMid m : R) :
    twiceBUpper half m + qMid * (m ^ 2 - (-m) ^ 2) + twiceBLower half m = 0 := by
  have h := abd_symmetric_B_zero half m
  calc
    twiceBUpper half m + qMid * (m ^ 2 - (-m) ^ 2) + twiceBLower half m
        = (twiceBUpper half m + twiceBLower half m) + qMid * (m ^ 2 - (-m) ^ 2) := by ring
    _ = 0 := by rw [h]; ring

section Energy

open Matrix

variable {S : Type _} [CommRing S] {ι : Type _} [Fintype ι]

/-- Twice the quadratic energy of the stiffness `K` at `x`: `2ψ(x) = xᵀ K x`. -/
def twicePsi (K : Matrix ι ι S) (x : ι → S) : S :=
  x ⬝ᵥ (K *ᵥ x)

/-- The energy vanishes at zero strain. -/
theorem twicePsi_zero (K : Matrix ι ι S) : twicePsi K 0 = 0 := by
  simp [twicePsi]

/-- A symmetric stiffness pairs `x` with `y` as it pairs `y` with `x`. -/
theorem cross_symm (K : Matrix ι ι S) (hK : Kᵀ = K) (x y : ι → S) :
    y ⬝ᵥ (K *ᵥ x) = x ⬝ᵥ (K *ᵥ y) := by
  calc
    y ⬝ᵥ (K *ᵥ x) = (y ᵥ* K) ⬝ᵥ x := dotProduct_mulVec y K x
    _ = (y ᵥ* Kᵀ) ⬝ᵥ x := by rw [hK]
    _ = (K *ᵥ y) ⬝ᵥ x := by rw [vecMul_transpose]
    _ = x ⬝ᵥ (K *ᵥ y) := dotProduct_comm _ _

theorem twicePsi_add (K : Matrix ι ι S) (hK : Kᵀ = K) (x y : ι → S) :
    twicePsi K (x + y) = twicePsi K x + twicePsi K y + 2 * (x ⬝ᵥ (K *ᵥ y)) := by
  unfold twicePsi
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, cross_symm K hK x y]
  ring

theorem cross_smul (K : Matrix ι ι S) (a b : S) (x y : ι → S) :
    (a • x) ⬝ᵥ (K *ᵥ (b • y)) = a * b * (x ⬝ᵥ (K *ᵥ y)) := by
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

theorem twicePsi_smul (K : Matrix ι ι S) (a : S) (x : ι → S) :
    twicePsi K (a • x) = a * a * twicePsi K x := by
  unfold twicePsi
  exact cross_smul K a a x x

/-- The chord gap of a symmetric quadratic energy is `t (1 − t)` times the energy of the chord. -/
theorem twicePsi_chord_gap (K : Matrix ι ι S) (hK : Kᵀ = K) (t : S) (x y : ι → S) :
    t * twicePsi K x + (1 - t) * twicePsi K y - twicePsi K (t • x + (1 - t) • y) =
      t * (1 - t) * twicePsi K (x - y) := by
  have hxy : x - y = (1 : S) • x + (-1 : S) • y := by
    rw [one_smul, neg_one_smul, sub_eq_add_neg]
  rw [twicePsi_add K hK, twicePsi_smul, twicePsi_smul, cross_smul, hxy, twicePsi_add K hK, twicePsi_smul,
    twicePsi_smul, cross_smul]
  ring

omit [CommRing S] [Fintype ι] in
/-- The laminate stiffness `[[A, B], [Bᵀ, D]]` of symmetric `A` and `D` is symmetric. -/
theorem abd_block_symm {n : Type _} (A B D : Matrix n n S) (hA : Aᵀ = A) (hD : Dᵀ = D) :
    (fromBlocks A B Bᵀ D)ᵀ = fromBlocks A B Bᵀ D := by
  rw [fromBlocks_transpose, hA, hD, transpose_transpose]

end Energy

section Convex

open Matrix

variable {F : Type _} [LinearOrderedField F] {ι : Type _} [Fintype ι]

/-- A symmetric, positive semi-definite stiffness has a chord-convex energy. -/
theorem abd_chord_convex (K : Matrix ι ι F) (hK : Kᵀ = K) (hpsd : ∀ v, 0 ≤ twicePsi K v) (t : F) (h0 : 0 ≤ t)
    (h1 : t ≤ 1) (x y : ι → F) :
    twicePsi K (t • x + (1 - t) • y) ≤ t * twicePsi K x + (1 - t) * twicePsi K y := by
  have hg := twicePsi_chord_gap K hK t x y
  have hn : 0 ≤ t * (1 - t) * twicePsi K (x - y) :=
    mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (hpsd _)
  linarith

/-- The laminate energy `ψ(ε⁰, κ)` is chord-convex whenever its stiffness is positive semi-definite. -/
theorem laminate_psi_chord_convex {n : Type _} [Fintype n] (A B D : Matrix n n F) (hA : Aᵀ = A) (hD : Dᵀ = D)
    (hpsd : ∀ v, 0 ≤ twicePsi (fromBlocks A B Bᵀ D) v) (t : F) (h0 : 0 ≤ t) (h1 : t ≤ 1) (x y : n ⊕ n → F) :
    twicePsi (fromBlocks A B Bᵀ D) (t • x + (1 - t) • y) ≤
      t * twicePsi (fromBlocks A B Bᵀ D) x + (1 - t) * twicePsi (fromBlocks A B Bᵀ D) y :=
  abd_chord_convex _ (abd_block_symm A B D hA hD) hpsd t h0 h1 x y

end Convex

end UMST.LaminateAbd
