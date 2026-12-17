(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ======================================================================== *)
(*  UMSTFormal.FFU.Group (FFU-L2-GROUP-LEAN) — twin of Lean/FFU/Group.lean. *)
(*  A group of Frugal Foundation Units whose joint admissibility follows    *)
(*  from each member unit's admissibility and whose coordination saving is  *)
(*  stated directly via UMSTFormal.Coordination.CooperationSaving.          *)
(*                                                                          *)
(*  Zero Axiom, Parameter or Admitted.                                      *)
(* ======================================================================== *)

From Stdlib Require Import List Reals Lra.
Require Import UMSTFormal.Process UMSTFormal.ConditionalInformation UMSTFormal.FFU.Unit UMSTFormal.Coordination.CooperationSaving.
Open Scope R_scope.

Record UnitGroup (S : Type) : Type := mkUnitGroup {
  group_members : list (FrugalUnit S)
}.

Definition group_admissible {S : Type} (g : UnitGroup S) : Prop :=
  forall u, In u (group_members S g) -> admissible_unit u.

Theorem group_admissible_of_members {S : Type} (g : UnitGroup S) :
    group_admissible g <-> (forall u, In u (group_members S g) -> admissible_unit u).
Proof.
  tauto.
Qed.

Theorem group_empty_member_inadmissible {S : Type} (g : UnitGroup S)
    (u : FrugalUnit S) (hu : In u (group_members S g))
    (hEmpty : exists s, In s (unit_consumed S u) /\ unit_return S u s = nil) :
    ~ group_admissible g.
Proof.
  intro hGrp.
  apply (empty_return_inadmissible u hEmpty).
  exact (hGrp u hu).
Qed.

Theorem group_coordination_saving_from_erase (T hA hB hAB : R)
    (hT : 0 < T)
    (hMi : 0 <= mutualInformation hA hB hAB)
    (hLeA : mutualInformation hA hB hAB <= hA)
    (hLeB : mutualInformation hA hB hAB <= hB) :
    gluedFloor T hAB = separateFloor T hA hB - savingFloor T hA hB hAB /\
    0 <= savingFloor T hA hB hAB /\
    savingFloor T hA hB hAB <= kB * T * Rmin hA hB.
Proof.
  exact (glued_floor_saving T hA hB hAB hT hMi hLeA hLeB).
Qed.

Theorem group_coordination_saving_secondLaw (T W_A W_B W_AB hA hB hAB : R)
    (hT : 0 < T)
    (hA_sl : hA <= W_A / T)
    (hB_sl : hB <= W_B / T)
    (hAB_sl : hAB <= W_AB / T) :
    let excessA := kB * W_A - kB * T * hA in
    let excessB := kB * W_B - kB * T * hB in
    0 <= excessA /\ 0 <= excessB /\
    kB * W_A + kB * W_B - kB * W_AB <= excessA + excessB + savingFloor T hA hB hAB.
Proof.
  exact (coordinationSaving_secondLaw T W_A W_B W_AB hA hB hAB hT hA_sl hB_sl hAB_sl).
Qed.
