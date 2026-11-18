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

  Second law: `B = 0` decouples membrane and bending energy, so the laminate's strain energy
  `ψ = ½ εᵀ A ε + ½ κᵀ D κ` is a sum of two quadratic forms, each convex when `A` and `D` are positive definite (the
  passive route, `ConvexPhiDissipation`); the coupling term it removes is the only sign-indefinite cross term.
-/
import Mathlib.Tactic.Ring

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

end UMST.LaminateAbd
