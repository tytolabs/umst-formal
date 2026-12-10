(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)

(* ===================================================================== *)
(*  UMST-Formal: UrgeClosedLoopWitness.v                                  *)
(*                                                                        *)
(*  Constructive Coq twin of Lean/Urge/ClosedLoopWitness.lean (15 items).*)
(* ===================================================================== *)

From Stdlib Require Import String QArith ZArith Bool List PeanoNat Lia.
Import ListNotations.

Open Scope string_scope.

(* ---- Section 1: Residue tags + messy witness carriers ---- *)

Inductive Residue :=
  | RNoCandidates
  | RAllInadmissible
  | RAllExcludedByCBF
  | RAllExcludedByDEC
  | RUntaggedConstant
  | RNoStrictImprovement.

Definition residueConstructorTag (r : Residue) : string :=
  match r with
  | RNoCandidates        => "NoCandidates"
  | RAllInadmissible     => "AllInadmissible"
  | RAllExcludedByCBF    => "AllExcludedByCbf"
  | RAllExcludedByDEC    => "AllExcludedByDec"
  | RUntaggedConstant    => "UntaggedConstant"
  | RNoStrictImprovement => "NoStrictImprovement"
  end.

Theorem noCandidates_tag : residueConstructorTag RNoCandidates = "NoCandidates".
Proof. reflexivity. Qed.

Theorem allInadmissible_tag : residueConstructorTag RAllInadmissible = "AllInadmissible".
Proof. reflexivity. Qed.

Theorem allExcludedByCBF_tag : residueConstructorTag RAllExcludedByCBF = "AllExcludedByCbf".
Proof. reflexivity. Qed.

Theorem allExcludedByDEC_tag : residueConstructorTag RAllExcludedByDEC = "AllExcludedByDec".
Proof. reflexivity. Qed.

Theorem untaggedConstant_tag : residueConstructorTag RUntaggedConstant = "UntaggedConstant".
Proof. reflexivity. Qed.

Theorem noStrictImprovement_tag :
  residueConstructorTag RNoStrictImprovement = "NoStrictImprovement".
Proof. reflexivity. Qed.

Record ClosedLoopResidueCounts := mkCLRC {
  clrc_noCandidates        : nat;
  clrc_allInadmissible     : nat;
  clrc_allExcludedByCBF    : nat;
  clrc_allExcludedByDEC    : nat;
  clrc_untaggedConstant    : nat;
  clrc_noStrictImprovement : nat;
}.

Definition countsZero : ClosedLoopResidueCounts := mkCLRC 0 0 0 0 0 0.

Definition countsTotal (c : ClosedLoopResidueCounts) : nat :=
  clrc_noCandidates c + clrc_allInadmissible c + clrc_allExcludedByCBF c +
  clrc_allExcludedByDEC c + clrc_untaggedConstant c + clrc_noStrictImprovement c.

Definition closedLoopResidueCountOf (c : ClosedLoopResidueCounts) (r : Residue) : nat :=
  match r with
  | RNoCandidates        => clrc_noCandidates c
  | RAllInadmissible     => clrc_allInadmissible c
  | RAllExcludedByCBF    => clrc_allExcludedByCBF c
  | RAllExcludedByDEC    => clrc_allExcludedByDEC c
  | RUntaggedConstant    => clrc_untaggedConstant c
  | RNoStrictImprovement => clrc_noStrictImprovement c
  end.

Definition incrementClosedLoopResidueCount (c : ClosedLoopResidueCounts) (r : Residue) :
    ClosedLoopResidueCounts :=
  match r with
  | RNoCandidates =>
      mkCLRC (S (clrc_noCandidates c)) (clrc_allInadmissible c) (clrc_allExcludedByCBF c)
             (clrc_allExcludedByDEC c) (clrc_untaggedConstant c) (clrc_noStrictImprovement c)
  | RAllInadmissible =>
      mkCLRC (clrc_noCandidates c) (S (clrc_allInadmissible c)) (clrc_allExcludedByCBF c)
             (clrc_allExcludedByDEC c) (clrc_untaggedConstant c) (clrc_noStrictImprovement c)
  | RAllExcludedByCBF =>
      mkCLRC (clrc_noCandidates c) (clrc_allInadmissible c) (S (clrc_allExcludedByCBF c))
             (clrc_allExcludedByDEC c) (clrc_untaggedConstant c) (clrc_noStrictImprovement c)
  | RAllExcludedByDEC =>
      mkCLRC (clrc_noCandidates c) (clrc_allInadmissible c) (clrc_allExcludedByCBF c)
             (S (clrc_allExcludedByDEC c)) (clrc_untaggedConstant c) (clrc_noStrictImprovement c)
  | RUntaggedConstant =>
      mkCLRC (clrc_noCandidates c) (clrc_allInadmissible c) (clrc_allExcludedByCBF c)
             (clrc_allExcludedByDEC c) (S (clrc_untaggedConstant c)) (clrc_noStrictImprovement c)
  | RNoStrictImprovement =>
      mkCLRC (clrc_noCandidates c) (clrc_allInadmissible c) (clrc_allExcludedByCBF c)
             (clrc_allExcludedByDEC c) (clrc_untaggedConstant c) (S (clrc_noStrictImprovement c))
  end.

Record ObservedDeltaF := mkObservedDeltaF {
  odf_src      : Q;
  odf_observed : Q;
}.

Definition observedDeltaF (d : ObservedDeltaF) : Q :=
  (odf_observed d - odf_src d)%Q.

Definition observedDeltaFCompute (src observed : Q) : Q :=
  (observed - src)%Q.

Theorem observedDeltaF_eq_compute (d : ObservedDeltaF) :
  observedDeltaF d = observedDeltaFCompute (odf_src d) (odf_observed d).
Proof. reflexivity. Qed.

Record MessyWitness := mkMessyWitness {
  mw_counts         : ClosedLoopResidueCounts;
  mw_observedDeltaF : list ObservedDeltaF;
}.

Definition emptyMessyWitness : MessyWitness := mkMessyWitness countsZero [].

Definition addMessyObservedDelta (w : MessyWitness) (d : ObservedDeltaF) : MessyWitness :=
  mkMessyWitness (mw_counts w) (mw_observedDeltaF w ++ [d]).

Definition recordMessyResidue (w : MessyWitness) (r : Residue) : MessyWitness :=
  mkMessyWitness (incrementClosedLoopResidueCount (mw_counts w) r) (mw_observedDeltaF w).

Record ExcitementOccupancyFeedback := mkEOF {
  eof_residueTotal       : nat;
  eof_deltaFSteps        : nat;
  eof_occupancySurrogate : nat;
}.

Definition occupancyFromWitness (w : MessyWitness) : ExcitementOccupancyFeedback :=
  let rt := countsTotal (mw_counts w) in
  let ds := length (mw_observedDeltaF w) in
  mkEOF rt ds (rt * 1000 + ds).

(* ---- Section 2: Typed refusal + strict improvement ---- *)

Inductive ClosedLoopRefusal :=
  | CR_ExcitementResidue (r : Residue)
  | CR_SecondArgmin
  | CR_F64DeltaF
  | CR_OpenLoopIsolation.

Inductive ClosedLoopStepVerdict :=
  | CLV_Accepted (feedback : ExcitementOccupancyFeedback)
  | CLV_Refused (refusal : ClosedLoopRefusal).

Definition refuseClosedLoopF64DeltaF : sum Empty_set ClosedLoopRefusal :=
  inr CR_F64DeltaF.

Definition refuseClosedLoopOpenLoopIsolation : sum Empty_set ClosedLoopRefusal :=
  inr CR_OpenLoopIsolation.

Record ThermoState := mkThermoState {
  ts_mass       : Q;
  ts_freeEnergy : Q;
  ts_entropy    : Q;
  ts_temp       : Q;
}.

Record JointThermoSpec := mkJointThermoSpec {
  jt_internalEnergy  : ThermoState -> Q;
  jt_entropy         : ThermoState -> Q;
  jt_mutualInfo      : ThermoState -> Q;
  jt_temperature     : ThermoState -> Q;
  jt_temperature_pos : forall s, (0 < jt_temperature s)%Q;
}.

Theorem closedLoopJointThermo : JointThermoSpec.
Proof.
  refine (mkJointThermoSpec ts_freeEnergy (fun _ => 0%Q) (fun _ => 0%Q) (fun _ => 1%Q) _).
  intro s. unfold Qlt. simpl. lia.
Qed.

Record Cand := mkCand {
  cand_id  : nat;
  cand_tgt : ThermoState;
}.

Definition qlt_b (a b : Q) : bool :=
  Z.ltb (Qnum a * Z.pos (Qden b)) (Qnum b * Z.pos (Qden a)).

Definition strictImprovement (src : ThermoState) (c : Cand) : bool :=
  qlt_b (ts_freeEnergy (cand_tgt c)) (ts_freeEnergy src).

Definition strictImprovementSuccessors (src : ThermoState) (cs : list Cand) : list Cand :=
  filter (strictImprovement src) cs.

Definition closedLoopSelectList (prior : ThermoState) (cs : list Cand) : sum Cand Residue :=
  match cs with
  | [] => inr RNoCandidates
  | c :: _ => inl c
  end.

Theorem closedLoopEmpty (prior : ThermoState) :
  closedLoopSelectList prior [] = inr RNoCandidates.
Proof. reflexivity. Qed.

Definition observedDeltaFFromCand (src : ThermoState) (c : Cand) : ObservedDeltaF :=
  mkObservedDeltaF (ts_freeEnergy src) (ts_freeEnergy (cand_tgt c)).

Definition witnessClosedLoopStep (w : MessyWitness) (src : ThermoState) (cs : list Cand) :
    MessyWitness * ClosedLoopStepVerdict :=
  match cs with
  | [] =>
      match closedLoopSelectList src [] with
      | inl _ => (w, CLV_Refused (CR_ExcitementResidue RNoCandidates))
      | inr r => (recordMessyResidue w r, CLV_Refused (CR_ExcitementResidue r))
      end
  | _ :: _ =>
      match strictImprovementSuccessors src cs with
      | [] =>
          (recordMessyResidue w RNoStrictImprovement,
           CLV_Refused (CR_ExcitementResidue RNoStrictImprovement))
      | improving =>
          match closedLoopSelectList src improving with
          | inl c =>
              let delta := observedDeltaFFromCand src c in
              let w' := addMessyObservedDelta w delta in
              (w', CLV_Accepted (occupancyFromWitness w'))
          | inr r =>
              (recordMessyResidue w r, CLV_Refused (CR_ExcitementResidue r))
          end
      end
  end.

(* ---- Section 3: Fixtures & witness theorems ---- *)

Definition acceptSrc : ThermoState := mkThermoState (2400#1) (10#1) 0%Q 0%Q.
Definition acceptTgt : ThermoState := mkThermoState (2400#1) (3#1) 0%Q 0%Q.
Definition acceptCandidate : Cand := mkCand 1 acceptTgt.

Definition refuseSrc : ThermoState := mkThermoState (2400#1) (2#1) 0%Q 0%Q.
Definition refuseTgt : ThermoState := refuseSrc.
Definition refuseCandidate : Cand := mkCand 0 refuseTgt.

Theorem fixtureStrictImprovementAccept :
  strictImprovement acceptSrc acceptCandidate = true.
Proof. reflexivity. Qed.

Theorem fixtureStrictImprovementRefuse :
  strictImprovement refuseSrc refuseCandidate = false.
Proof. reflexivity. Qed.

Theorem fixtureAcceptRecordsDelta :
  strictImprovement acceptSrc acceptCandidate = true /\
  occupancyFromWitness
    (addMessyObservedDelta emptyMessyWitness
      (observedDeltaFFromCand acceptSrc acceptCandidate)) =
    mkEOF 0 1 1.
Proof. split; reflexivity. Qed.

Theorem fixtureRefuseNoCandidates :
  let p := witnessClosedLoopStep emptyMessyWitness acceptSrc [] in
  snd p = CLV_Refused (CR_ExcitementResidue RNoCandidates) /\
  closedLoopResidueCountOf (mw_counts (fst p)) RNoCandidates = 1%nat.
Proof. split; reflexivity. Qed.

Theorem refuseF64DeltaFPositive :
  refuseClosedLoopF64DeltaF = inr CR_F64DeltaF.
Proof. reflexivity. Qed.

Theorem refuseOpenLoopIsolationPositive :
  refuseClosedLoopOpenLoopIsolation = inr CR_OpenLoopIsolation.
Proof. reflexivity. Qed.
