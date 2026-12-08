(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(**
  UMST-Formal: Coq/UrgeKleisliRecover.v

  Rocq/Coq twin of [Lean/Urge/KleisliRecover.lean].
  Meso acting Urge — operator verb [recover] as Kleisli arrow:
  MergeSafe witness, network egress entity check, Excitement argmin gate,
  and positive refusal of rsync theater.
*)

From Stdlib Require Import Bool Arith List.
Import ListNotations.

Module UMST_Urge_KleisliRecover.

(* ================================================================ *)
(* SECTION 1: Carriers and Kleisli arrow witness                    *)
(* ================================================================ *)

Inductive RecoverOperatorVerb : Type :=
  | RVerbRecover.

Inductive NetworkEgressClass : Type :=
  | EgressEmpty
  | TailscaleAdmin
  | Undeclared.

Definition networkEgressAdmits (c : NetworkEgressClass) : bool :=
  match c with
  | EgressEmpty => true
  | TailscaleAdmin => true
  | Undeclared => false
  end.

Inductive RecoverReplicaClass : Type :=
  | ForgePrimary
  | DarwinScratch
  | OfflineLuks.

Definition replicaEgressEmpty (c : RecoverReplicaClass) : bool :=
  match c with
  | OfflineLuks => true
  | DarwinScratch => true
  | ForgePrimary => false
  end.

Definition classifyNetworkEgress (c : RecoverReplicaClass) : NetworkEgressClass :=
  if replicaEgressEmpty c then EgressEmpty else TailscaleAdmin.

Record RecoverMergeSafeWitness : Type := mkRecoverMergeSafeWitness {
  rmsw_ok : bool
}.

Definition recoverMergeSafeAdmits (w : RecoverMergeSafeWitness) : bool :=
  rmsw_ok w.

Record RecoverUcrsStamp : Type := mkRecoverUcrsStamp {
  rucrs_seq      : nat;
  rucrs_wallHasT : bool
}.

Record RecoverRecoverySnapshot : Type := mkRecoverRecoverySnapshot {
  rrs_snapshotId       : nat;
  rrs_headDensity      : nat;
  rrs_ucrs             : RecoverUcrsStamp;
  rrs_mergeSafe        : RecoverMergeSafeWitness;
  rrs_provenanceIntact : bool;
  rrs_replica          : RecoverReplicaClass
}.

Record RecoverRecoveryWitness : Type := mkRecoverRecoveryWitness {
  rrw_ucrs             : RecoverUcrsStamp;
  rrw_mergeSafe        : RecoverMergeSafeWitness;
  rrw_provenanceIntact : bool
}.

Inductive KleisliGateKind : Type :=
  | GateExcitementArgmin
  | GateCheckBeforeSyncInbound
  | GateFrugalMiObservation.

Record RecoverKleisliArrow : Type := mkRecoverKleisliArrow {
  rka_verb      : RecoverOperatorVerb;
  rka_mergeSafe : RecoverMergeSafeWitness;
  rka_egress    : NetworkEgressClass;
  rka_snapshot  : RecoverRecoverySnapshot
}.

Record RecoverRecoveryMorphism : Type := mkRecoverRecoveryMorphism {
  rrm_fromSnapshot       : RecoverRecoverySnapshot;
  rrm_toReplica          : RecoverReplicaClass;
  rrm_witness            : RecoverRecoveryWitness;
  rrm_excitementSelected : bool
}.

Inductive RecoverVerdict : Type :=
  | RVerdictAdmitted
  | RVerdictMergeSafeRefused
  | RVerdictNetworkEgressRefused
  | RVerdictRsyncTheaterRefused
  | RVerdictProductionWiredRefused
  | RVerdictExcitementResidue.

Inductive RecoverRefusal : Type :=
  | RRefMergeSafeRefused
  | RRefNetworkEgressRefused (c : NetworkEgressClass)
  | RRefRsyncTheaterRefused (snapshotId : nat)
  | RRefGateRejected (seq : nat)
  | RRefProvenanceLoss (snapshotId : nat)
  | RRefProductionWiredRefused
  | RRefSecondArgminRefused
  | RRefWrongGate (g : KleisliGateKind).

Record RecoverVerbRow : Type := mkRecoverVerbRow {
  rvr_verb               : RecoverOperatorVerb;
  rvr_kleisliGate        : KleisliGateKind;
  rvr_mergeSafeRequired  : bool;
  rvr_excitementRequired : bool;
  rvr_entityCheckEgress  : bool
}.

Definition recoverVerbRowPin : RecoverVerbRow :=
  mkRecoverVerbRow RVerbRecover GateExcitementArgmin true true true.

Definition kleisliGateMatchesRecover (g : KleisliGateKind) : bool :=
  match g with
  | GateExcitementArgmin => true
  | _ => false
  end.

(* ================================================================ *)
(* SECTION 2: Admissibility conjunct + positive refuse              *)
(* ================================================================ *)

Record RecoverAdmissibilityConjunct : Type := mkRecoverAdmissibilityConjunct {
  rac_gateOk              : bool;
  rac_mergeSafe           : bool;
  rac_excitementPreserves : bool;
  rac_egressOk            : bool
}.

Definition recoverConjunctAdmits (c : RecoverAdmissibilityConjunct) : bool :=
  andb (andb (andb (rac_gateOk c) (rac_mergeSafe c)) (rac_excitementPreserves c))
       (rac_egressOk c).

Inductive RecoverOperationClass : Type :=
  | OpTypedMorphism
  | OpRsyncTheater.

Definition evaluateRecoverOperation (op : RecoverOperationClass) : RecoverVerdict :=
  match op with
  | OpRsyncTheater => RVerdictRsyncTheaterRefused
  | OpTypedMorphism => RVerdictAdmitted
  end.

Definition witnessFromSnapshot (s : RecoverRecoverySnapshot) : RecoverRecoveryWitness :=
  mkRecoverRecoveryWitness (rrs_ucrs s) (rrs_mergeSafe s) (rrs_provenanceIntact s).

Definition recoverArrowAdmissible (a : RecoverKleisliArrow) : bool :=
  andb (recoverMergeSafeAdmits (rka_mergeSafe a)) (networkEgressAdmits (rka_egress a)).

Definition evaluateRecoverKleisli (a : RecoverKleisliArrow)
    : RecoverVerdict + RecoverRefusal :=
  if negb (recoverMergeSafeAdmits (rka_mergeSafe a)) then
    inr RRefMergeSafeRefused
  else if negb (networkEgressAdmits (rka_egress a)) then
    inr (RRefNetworkEgressRefused (rka_egress a))
  else
    inl RVerdictAdmitted.

Definition applyRecoverRecoveryMorphism (snapshot : RecoverRecoverySnapshot)
    (toReplica : RecoverReplicaClass) (conjunct : RecoverAdmissibilityConjunct)
    (excitementSelected : bool) : RecoverRecoveryMorphism + RecoverRefusal :=
  if negb (recoverConjunctAdmits conjunct) then
    inr (RRefGateRejected (rucrs_seq (rrs_ucrs snapshot)))
  else if negb (rmsw_ok (rrs_mergeSafe snapshot)) then
    inr RRefMergeSafeRefused
  else if negb (rrs_provenanceIntact snapshot) then
    inr (RRefProvenanceLoss (rrs_snapshotId snapshot))
  else if negb excitementSelected then
    inr (RRefProvenanceLoss (rrs_snapshotId snapshot))
  else
    inl (mkRecoverRecoveryMorphism snapshot toReplica (witnessFromSnapshot snapshot) excitementSelected).

Theorem recoverVerbRowMergeSafeRequired :
  rvr_mergeSafeRequired recoverVerbRowPin = true.
Proof. reflexivity. Qed.

Theorem recoverVerbRowExcitementRequired :
  rvr_excitementRequired recoverVerbRowPin = true.
Proof. reflexivity. Qed.

Theorem recoverVerbRowEntityCheckEgress :
  rvr_entityCheckEgress recoverVerbRowPin = true.
Proof. reflexivity. Qed.

(* ================================================================ *)
(* SECTION 3: Fixtures + witness theorems                           *)
(* ================================================================ *)

Definition recoverFixtureUcrs : RecoverUcrsStamp :=
  mkRecoverUcrsStamp 7 true.

Definition recoverFixtureMergeSafe : RecoverMergeSafeWitness :=
  mkRecoverMergeSafeWitness true.

Definition recoverFixtureSnapshot : RecoverRecoverySnapshot :=
  mkRecoverRecoverySnapshot 1 2400 recoverFixtureUcrs recoverFixtureMergeSafe true ForgePrimary.

Definition recoverFixtureConjunct : RecoverAdmissibilityConjunct :=
  mkRecoverAdmissibilityConjunct true true true true.

Definition recoverFixtureAdmittedArrow : RecoverKleisliArrow :=
  mkRecoverKleisliArrow RVerbRecover recoverFixtureMergeSafe TailscaleAdmin recoverFixtureSnapshot.

Definition recoverFixtureMergeFailArrow : RecoverKleisliArrow :=
  mkRecoverKleisliArrow RVerbRecover (mkRecoverMergeSafeWitness false) EgressEmpty recoverFixtureSnapshot.

Definition recoverFixtureEgressFailArrow : RecoverKleisliArrow :=
  mkRecoverKleisliArrow RVerbRecover recoverFixtureMergeSafe Undeclared recoverFixtureSnapshot.

Theorem recoverFixtureApplyMorphismOk :
  applyRecoverRecoveryMorphism recoverFixtureSnapshot OfflineLuks recoverFixtureConjunct true =
    inl (mkRecoverRecoveryMorphism recoverFixtureSnapshot OfflineLuks
           (witnessFromSnapshot recoverFixtureSnapshot) true).
Proof. reflexivity. Qed.

Theorem recoverFixtureAdmittedOk :
  evaluateRecoverKleisli recoverFixtureAdmittedArrow = inl RVerdictAdmitted.
Proof. reflexivity. Qed.

Theorem recoverFixtureMergeSafeRefused :
  evaluateRecoverKleisli recoverFixtureMergeFailArrow = inr RRefMergeSafeRefused.
Proof. reflexivity. Qed.

Theorem recoverFixtureEgressRefused :
  evaluateRecoverKleisli recoverFixtureEgressFailArrow =
    inr (RRefNetworkEgressRefused Undeclared).
Proof. reflexivity. Qed.

Theorem recoverClassifyOfflineLuksEgress :
  classifyNetworkEgress OfflineLuks = EgressEmpty.
Proof. reflexivity. Qed.

Theorem recoverFixtureWitnessPreservesUcrs :
  rrw_ucrs (witnessFromSnapshot recoverFixtureSnapshot) = recoverFixtureUcrs.
Proof. reflexivity. Qed.

Theorem recoverArrowAdmissibleFixture :
  recoverArrowAdmissible recoverFixtureAdmittedArrow = true.
Proof. reflexivity. Qed.

(* ================================================================ *)
(* SECTION 4: Landauer bridge + positive refusal                    *)
(* ================================================================ *)

Record RecoverHistoryMove : Type := mkRecoverHistoryMove {
  rhm_gateChecked  : Prop;
  rhm_mergeSafe    : Prop;
  rhm_provenanceOk : Prop
}.

Definition admissibleRecoverHistoryMove (h : RecoverHistoryMove) : Prop :=
  rhm_gateChecked h /\ rhm_mergeSafe h /\ rhm_provenanceOk h.

Theorem admissibleRecoverHistoryMove_intro :
  forall (h : RecoverHistoryMove),
    rhm_gateChecked h ->
    rhm_mergeSafe h ->
    rhm_provenanceOk h ->
    admissibleRecoverHistoryMove h.
Proof.
  intros h hg hm hp.
  unfold admissibleRecoverHistoryMove.
  exact (conj hg (conj hm hp)).
Qed.

Definition admitRecoverInbound : RecoverHistoryMove -> Prop :=
  admissibleRecoverHistoryMove.

Theorem kleisliRecoverPositiveRefuseNotSilent :
  evaluateRecoverOperation OpRsyncTheater <> RVerdictAdmitted.
Proof.
  unfold evaluateRecoverOperation.
  discriminate.
Qed.

End UMST_Urge_KleisliRecover.
