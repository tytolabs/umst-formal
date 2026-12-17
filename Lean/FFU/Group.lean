-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

import FFU.Unit
import Coordination.CooperationSaving

/-!
  # FFU.Group (`FFU-L2-GROUP-LEAN`)

  A group of Frugal Foundation Units (`UnitGroup`) as a limit / gluing in the
  admissible graph whose joint admissibility follows from each member unit's
  admissibility (`FFU.Unit.admissibleUnit`), and whose coordination saving is
  `k_B T ln 2 * I(A; B)` stated directly through the derived theorems of
  `Coordination.CooperationSaving` (never restating the definition).
-/

namespace UMST.FFU

open UMST UMST.LandauerLaw UMST.ProcessFamily UMST.InfoTheory UMST.InfoTheory.JointDist
open UMST.ConditionalInformation UMST.CostOfInformation UMST.Coordination.CooperationSaving

/-- A group of frugal units glued over a shared admissible limit graph. -/
structure UnitGroup (S : Type) where
  members : List (FrugalUnit S)

/-- Joint admissibility of a group: every member unit is admissible. -/
def groupAdmissible {S : Type} (g : UnitGroup S) : Prop :=
  ∀ u ∈ g.members, admissibleUnit u

/-- **ffu.group_admissible_of_members**:
    Gluing two frugal unit groups `g₁` and `g₂` is jointly admissible iff both
    constituent groups are jointly admissible. -/
theorem group_admissible_of_members {S : Type} (g₁ g₂ : UnitGroup S) :
    groupAdmissible ⟨g₁.members ++ g₂.members⟩ ↔
      groupAdmissible g₁ ∧ groupAdmissible g₂ := by
  constructor
  · intro h
    exact ⟨fun u hu => h u (List.mem_append_left _ hu),
           fun u hu => h u (List.mem_append_right _ hu)⟩
  · rintro ⟨h₁, h₂⟩ u hu
    rcases List.mem_append.mp hu with hu₁ | hu₂
    · exact h₁ u hu₁
    · exact h₂ u hu₂

/-- **ffu.group_empty_member_inadmissible**:
    If any member unit of the group has an empty evidence return on a consumed spine,
    the group fails joint admissibility (composing `empty_return_inadmissible`). -/
theorem group_empty_member_inadmissible {S : Type} (g : UnitGroup S)
    (u : FrugalUnit S) (hu : u ∈ g.members)
    (hEmpty : ∃ s ∈ u.consumed, u.evidenceReturn s = []) :
    ¬ groupAdmissible g := by
  intro hGrp
  exact empty_return_inadmissible u hEmpty (hGrp u hu)

/-- **ffu.group_coordination_saving_from_erase**:
    Composing `UMST.Coordination.CooperationSaving.glued_floor_saving` directly:
    gluing two units over a joint distribution `J` reduces the Landauer erasure floor
    by `savingFloor T J`, bounded between `0` and `kB * T * min(H(A), H(B))`. -/
theorem group_coordination_saving_from_erase {n m : ℕ} (T : ℝ) (hT : 0 < T)
    (J : JointDist n m) :
    gluedFloor T J = separateFloor T J - savingFloor T J ∧
      0 ≤ savingFloor T J ∧
      savingFloor T J ≤ kB * T * min (shannonEntropy (marginalX J)) (shannonEntropy (marginalY J)) :=
  glued_floor_saving T hT J

/-- **ffu.group_coordination_saving_secondLaw**:
    Composing `UMST.Coordination.CooperationSaving.coordinationSaving_secondLaw` directly:
    under the `SecondLaw` erase case, the net group work saving is bounded above by the
    separate erasure excesses plus `savingFloor T J`. -/
theorem group_coordination_saving_secondLaw {n m : ℕ}
    (bath : HeatBath) (W_A W_B W_AB : ℝ)
    (hn : 0 < n) (hm : 0 < m) (J : JointDist n m)
    (hA : SecondLaw (.erase ⟨bath, W_A⟩)
      (.transformation (marginalX J) (diracDist (⟨0, hn⟩ : Fin n))))
    (hB : SecondLaw (.erase ⟨bath, W_B⟩)
      (.transformation (marginalY J) (diracDist (⟨0, hm⟩ : Fin m))))
    (hAB : SecondLaw (.erase ⟨bath, W_AB⟩)
      (.transformation (flattenJoint J) (diracDist (⟨0, Nat.mul_pos hn hm⟩ : Fin (n * m))))) :
    let T := bath.bathTemp.val
    let excessA := kB * W_A - kB * T * shannonEntropy (marginalX J)
    let excessB := kB * W_B - kB * T * shannonEntropy (marginalY J)
    0 ≤ excessA ∧ 0 ≤ excessB ∧
      kB * W_A + kB * W_B - kB * W_AB ≤ excessA + excessB + savingFloor T J :=
  coordinationSaving_secondLaw bath W_A W_B W_AB hn hm J hA hB hAB

end UMST.FFU
