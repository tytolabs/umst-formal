-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
/-
  ShapeAdmissibleRegion (FORMAL-SHAPE-ADMISSIBLE-REGION):
  The admissible set of `SecondLaw` as an FRep / SDF shape:
    1. `residual_sublevel_admissible`: for a transition with free-energy change `dF`,
       work input `W_in`, and information-heat term `kBTI`, the residual
       `r = dF - W_in - kBTI` defines the FRep solid `{ r ≤ 0 }`, which coincides
       with the Clausius–Duhem / SecondLaw inequality `dF ≤ W_in + kBTI`.
    2. `frep_intersect_iff_conjunction`: CSG intersection `max r₁ r₂ ≤ 0 ↔ r₁ ≤ 0 ∧ r₂ ≤ 0`
       (composition of constraints preserves admissibility).
    3. `frep_union_iff_disjunction`: CSG union `min r₁ r₂ ≤ 0 ↔ r₁ ≤ 0 ∨ r₂ ≤ 0`
       (alternatives).
    4. `sdf_lipschitz_and_boundary`: a 1-Lipschitz signed distance function `sdf`
       vanishes exactly on the boundary (`sdf x = 0 ↔ onBoundary x`), and the
       1-Lipschitz inequality preserves the sublevel step bound.

  Zero custom axioms. Sole physical law: `UMST.ProcessFamily.SecondLaw`.
-/

import Process
import Convex.PassiveRoute
import Mathlib.Tactic

open UMST.ProcessFamily UMST.Core UMST.Real UMST.Convex.PassiveRoute

namespace UMST.ShapeAdmissibleRegion

/-- SecondLaw transition residual `r = dF - W_in - kBTI` as an FRep scalar field. -/
def secondLawResidual (dF wIn kBTI : ℝ) : ℝ :=
  dF - wIn - kBTI

/-- FRep solid membership predicate: sublevel set `{ r ≤ 0 }`. -/
def inFRepSolid (r : ℝ) : Prop :=
  r ≤ 0

/-- CSG FRep intersection (`max r₁ r₂`). -/
def frepIntersect (r₁ r₂ : ℝ) : ℝ :=
  max r₁ r₂

/-- CSG FRep union (`min r₁ r₂`). -/
def frepUnion (r₁ r₂ : ℝ) : ℝ :=
  min r₁ r₂

/-- **1. `shape.residual_sublevel_admissible`**: the FRep sublevel set
    `inFRepSolid (secondLawResidual dF wIn kBTI)` is equivalent to `dF ≤ wIn + kBTI`,
    and for a passive transition (`wIn = 0`, `kBTI = 0`, `dF = new.freeEnergy - old.freeEnergy`)
    with mass conservation, it enters `SecondLaw .transition`. -/
theorem residual_sublevel_admissible (dF wIn kBTI : ℝ) :
    inFRepSolid (secondLawResidual dF wIn kBTI) ↔ dF ≤ wIn + kBTI := by
  unfold inFRepSolid secondLawResidual
  constructor <;> intro h <;> linarith

theorem passive_residual_secondLaw {old new : RealThermodynamicState}
    (hm : CoreMassCond ℝ RealThermodynamicState old new)
    (hr : inFRepSolid (secondLawResidual (new.freeEnergy - old.freeEnergy) 0 0)) :
    SecondLaw .transition (.thermodynamic old new) := by
  have hle : new.freeEnergy - old.freeEnergy ≤ 0 := by
    have := (residual_sublevel_admissible (new.freeEnergy - old.freeEnergy) 0 0).mp hr
    linarith
  exact passive_inequality_secondLaw hm le_rfl (by linarith)

/-- **2. `shape.frep_intersect_iff_conjunction`**: CSG intersection (`max`) of FRep
    admissible regions is exact conjunction of their constraints. -/
theorem frep_intersect_iff_conjunction (r₁ r₂ : ℝ) :
    inFRepSolid (frepIntersect r₁ r₂) ↔ inFRepSolid r₁ ∧ inFRepSolid r₂ := by
  unfold inFRepSolid frepIntersect
  exact max_le_iff

/-- **3. `shape.frep_union_iff_disjunction`**: CSG union (`min`) of FRep regions is
    exact disjunction (alternatives). -/
theorem frep_union_iff_disjunction (r₁ r₂ : ℝ) :
    inFRepSolid (frepUnion r₁ r₂) ↔ inFRepSolid r₁ ∨ inFRepSolid r₂ := by
  unfold inFRepSolid frepUnion
  exact min_le_iff

/-- A 1-Lipschitz signed distance function on a metric-like carrier `(X, dist)` whose
    zero level set is `onBoundary`. -/
structure SignedDistance (X : Type*) where
  dist : X → X → ℝ
  sdf : X → ℝ
  onBoundary : X → Prop
  lipschitz : ∀ x y, |sdf x - sdf y| ≤ dist x y
  zeroIffBoundary : ∀ x, sdf x = 0 ↔ onBoundary x

/-- **4. `shape.sdf_lipschitz_and_boundary`**: a signed distance function is 1-Lipschitz,
    vanishes exactly on the boundary, and stepping by distance `d` from an interior point
    with `sdf x ≤ -d` stays inside the admissible region `{ sdf y ≤ 0 }`. -/
theorem sdf_lipschitz_and_boundary {X : Type*} (S : SignedDistance X) (x y : X) :
    |S.sdf x - S.sdf y| ≤ S.dist x y ∧
    (S.sdf x = 0 ↔ S.onBoundary x) ∧
    (S.sdf x + S.dist x y ≤ 0 → inFRepSolid (S.sdf y)) := by
  refine ⟨S.lipschitz x y, S.zeroIffBoundary x, ?_⟩
  intro hstep
  unfold inFRepSolid
  have hlip := abs_le.mp (S.lipschitz x y)
  linarith [hlip.1]

end UMST.ShapeAdmissibleRegion
