-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --safe #-}

module UrgeKleisliRecover where

open import Data.Bool using (Bool; true; false; _∧_; not; if_then_else_)
open import Data.Nat using (ℕ)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

-- ================================================================
-- SECTION 1: Carriers and Kleisli arrow witness
-- ================================================================

data RecoverOperatorVerb : Set where
  verbRecover : RecoverOperatorVerb

data NetworkEgressClass : Set where
  egressEmpty    : NetworkEgressClass
  tailscaleAdmin : NetworkEgressClass
  undeclared     : NetworkEgressClass

networkEgressAdmits : NetworkEgressClass → Bool
networkEgressAdmits egressEmpty    = true
networkEgressAdmits tailscaleAdmin = true
networkEgressAdmits undeclared     = false

data RecoverReplicaClass : Set where
  forgePrimary  : RecoverReplicaClass
  darwinScratch : RecoverReplicaClass
  offlineLuks   : RecoverReplicaClass

replicaEgressEmpty : RecoverReplicaClass → Bool
replicaEgressEmpty offlineLuks   = true
replicaEgressEmpty darwinScratch = true
replicaEgressEmpty forgePrimary  = false

classifyNetworkEgress : RecoverReplicaClass → NetworkEgressClass
classifyNetworkEgress c = if replicaEgressEmpty c then egressEmpty else tailscaleAdmin

record RecoverMergeSafeWitness : Set where
  constructor mkRecoverMergeSafeWitness
  field
    ok : Bool

recoverMergeSafeAdmits : RecoverMergeSafeWitness → Bool
recoverMergeSafeAdmits w = RecoverMergeSafeWitness.ok w

record RecoverUcrsStamp : Set where
  constructor mkRecoverUcrsStamp
  field
    seq      : ℕ
    wallHasT : Bool

record RecoverRecoverySnapshot : Set where
  constructor mkRecoverRecoverySnapshot
  field
    snapshotId       : ℕ
    headDensity      : ℕ
    ucrs             : RecoverUcrsStamp
    mergeSafe        : RecoverMergeSafeWitness
    provenanceIntact : Bool
    replica          : RecoverReplicaClass

record RecoverRecoveryWitness : Set where
  constructor mkRecoverRecoveryWitness
  field
    ucrs             : RecoverUcrsStamp
    mergeSafe        : RecoverMergeSafeWitness
    provenanceIntact : Bool

data KleisliGateKind : Set where
  excitementArgmin           : KleisliGateKind
  gateCheckBeforeSyncInbound : KleisliGateKind
  frugalMiObservation        : KleisliGateKind

record RecoverKleisliArrow : Set where
  constructor mkRecoverKleisliArrow
  field
    verb      : RecoverOperatorVerb
    mergeSafe : RecoverMergeSafeWitness
    egress    : NetworkEgressClass
    snapshot  : RecoverRecoverySnapshot

record RecoverRecoveryMorphism : Set where
  constructor mkRecoverRecoveryMorphism
  field
    fromSnapshot       : RecoverRecoverySnapshot
    toReplica          : RecoverReplicaClass
    witness            : RecoverRecoveryWitness
    excitementSelected : Bool

data RecoverVerdict : Set where
  admitted               : RecoverVerdict
  mergeSafeRefused       : RecoverVerdict
  networkEgressRefused   : RecoverVerdict
  rsyncTheaterRefused    : RecoverVerdict
  productionWiredRefused : RecoverVerdict
  excitementResidue      : RecoverVerdict

data RecoverRefusal : Set where
  refMergeSafeRefused       : RecoverRefusal
  refNetworkEgressRefused   : NetworkEgressClass → RecoverRefusal
  refRsyncTheaterRefused    : ℕ → RecoverRefusal
  refGateRejected           : ℕ → RecoverRefusal
  refProvenanceLoss         : ℕ → RecoverRefusal
  refProductionWiredRefused : RecoverRefusal
  refSecondArgminRefused    : RecoverRefusal
  refWrongGate              : KleisliGateKind → RecoverRefusal

record RecoverVerbRow : Set where
  constructor mkRecoverVerbRow
  field
    verb               : RecoverOperatorVerb
    kleisliGate        : KleisliGateKind
    mergeSafeRequired  : Bool
    excitementRequired : Bool
    entityCheckEgress  : Bool

recoverVerbRowPin : RecoverVerbRow
recoverVerbRowPin = mkRecoverVerbRow verbRecover excitementArgmin true true true

-- ================================================================
-- SECTION 2: Admissibility conjunct + positive refuse
-- ================================================================

record RecoverAdmissibilityConjunct : Set where
  constructor mkRecoverAdmissibilityConjunct
  field
    gateOk              : Bool
    mergeSafe           : Bool
    excitementPreserves : Bool
    egressOk            : Bool

recoverConjunctAdmits : RecoverAdmissibilityConjunct → Bool
recoverConjunctAdmits c =
  RecoverAdmissibilityConjunct.gateOk c
  ∧ RecoverAdmissibilityConjunct.mergeSafe c
  ∧ RecoverAdmissibilityConjunct.excitementPreserves c
  ∧ RecoverAdmissibilityConjunct.egressOk c

data RecoverOperationClass : Set where
  typedMorphism : RecoverOperationClass
  rsyncTheater  : RecoverOperationClass

evaluateRecoverOperation : RecoverOperationClass → RecoverVerdict
evaluateRecoverOperation rsyncTheater  = rsyncTheaterRefused
evaluateRecoverOperation typedMorphism = admitted

witnessFromSnapshot : RecoverRecoverySnapshot → RecoverRecoveryWitness
witnessFromSnapshot s =
  mkRecoverRecoveryWitness
    (RecoverRecoverySnapshot.ucrs s)
    (RecoverRecoverySnapshot.mergeSafe s)
    (RecoverRecoverySnapshot.provenanceIntact s)

recoverArrowAdmissible : RecoverKleisliArrow → Bool
recoverArrowAdmissible a =
  recoverMergeSafeAdmits (RecoverKleisliArrow.mergeSafe a)
  ∧ networkEgressAdmits (RecoverKleisliArrow.egress a)

evaluateRecoverKleisli : RecoverKleisliArrow → RecoverVerdict ⊎ RecoverRefusal
evaluateRecoverKleisli a =
  if not (recoverMergeSafeAdmits (RecoverKleisliArrow.mergeSafe a)) then
    inj₂ refMergeSafeRefused
  else if not (networkEgressAdmits (RecoverKleisliArrow.egress a)) then
    inj₂ (refNetworkEgressRefused (RecoverKleisliArrow.egress a))
  else
    inj₁ admitted

applyRecoverRecoveryMorphism
  : RecoverRecoverySnapshot → RecoverReplicaClass → RecoverAdmissibilityConjunct → Bool
  → RecoverRecoveryMorphism ⊎ RecoverRefusal
applyRecoverRecoveryMorphism snapshot toReplica conjunct excitementSelected =
  if not (recoverConjunctAdmits conjunct) then
    inj₂ (refGateRejected (RecoverUcrsStamp.seq (RecoverRecoverySnapshot.ucrs snapshot)))
  else if not (RecoverMergeSafeWitness.ok (RecoverRecoverySnapshot.mergeSafe snapshot)) then
    inj₂ refMergeSafeRefused
  else if not (RecoverRecoverySnapshot.provenanceIntact snapshot) then
    inj₂ (refProvenanceLoss (RecoverRecoverySnapshot.snapshotId snapshot))
  else if not excitementSelected then
    inj₂ (refProvenanceLoss (RecoverRecoverySnapshot.snapshotId snapshot))
  else
    inj₁ (mkRecoverRecoveryMorphism snapshot toReplica (witnessFromSnapshot snapshot) excitementSelected)

recoverVerbRowMergeSafeRequired : RecoverVerbRow.mergeSafeRequired recoverVerbRowPin ≡ true
recoverVerbRowMergeSafeRequired = refl

recoverVerbRowExcitementRequired : RecoverVerbRow.excitementRequired recoverVerbRowPin ≡ true
recoverVerbRowExcitementRequired = refl

recoverVerbRowEntityCheckEgress : RecoverVerbRow.entityCheckEgress recoverVerbRowPin ≡ true
recoverVerbRowEntityCheckEgress = refl

-- ================================================================
-- SECTION 3: Fixtures + witness theorems
-- ================================================================

recoverFixtureUcrs : RecoverUcrsStamp
recoverFixtureUcrs = mkRecoverUcrsStamp 7 true

recoverFixtureMergeSafe : RecoverMergeSafeWitness
recoverFixtureMergeSafe = mkRecoverMergeSafeWitness true

recoverFixtureSnapshot : RecoverRecoverySnapshot
recoverFixtureSnapshot =
  mkRecoverRecoverySnapshot 1 2400 recoverFixtureUcrs recoverFixtureMergeSafe true forgePrimary

recoverFixtureConjunct : RecoverAdmissibilityConjunct
recoverFixtureConjunct = mkRecoverAdmissibilityConjunct true true true true

recoverFixtureAdmittedArrow : RecoverKleisliArrow
recoverFixtureAdmittedArrow =
  mkRecoverKleisliArrow verbRecover recoverFixtureMergeSafe tailscaleAdmin recoverFixtureSnapshot

recoverFixtureMergeFailArrow : RecoverKleisliArrow
recoverFixtureMergeFailArrow =
  mkRecoverKleisliArrow verbRecover (mkRecoverMergeSafeWitness false) egressEmpty recoverFixtureSnapshot

recoverFixtureEgressFailArrow : RecoverKleisliArrow
recoverFixtureEgressFailArrow =
  mkRecoverKleisliArrow verbRecover recoverFixtureMergeSafe undeclared recoverFixtureSnapshot

recoverFixtureApplyMorphismOk :
  applyRecoverRecoveryMorphism recoverFixtureSnapshot offlineLuks recoverFixtureConjunct true
    ≡ inj₁ (mkRecoverRecoveryMorphism recoverFixtureSnapshot offlineLuks
              (witnessFromSnapshot recoverFixtureSnapshot) true)
recoverFixtureApplyMorphismOk = refl

recoverFixtureAdmittedOk : evaluateRecoverKleisli recoverFixtureAdmittedArrow ≡ inj₁ admitted
recoverFixtureAdmittedOk = refl

recoverFixtureMergeSafeRefused :
  evaluateRecoverKleisli recoverFixtureMergeFailArrow ≡ inj₂ refMergeSafeRefused
recoverFixtureMergeSafeRefused = refl

recoverFixtureEgressRefused :
  evaluateRecoverKleisli recoverFixtureEgressFailArrow
    ≡ inj₂ (refNetworkEgressRefused undeclared)
recoverFixtureEgressRefused = refl

recoverClassifyOfflineLuksEgress : classifyNetworkEgress offlineLuks ≡ egressEmpty
recoverClassifyOfflineLuksEgress = refl

recoverFixtureWitnessPreservesUcrs :
  RecoverRecoveryWitness.ucrs (witnessFromSnapshot recoverFixtureSnapshot) ≡ recoverFixtureUcrs
recoverFixtureWitnessPreservesUcrs = refl

recoverArrowAdmissibleFixture : recoverArrowAdmissible recoverFixtureAdmittedArrow ≡ true
recoverArrowAdmissibleFixture = refl

-- ================================================================
-- SECTION 4: Landauer bridge + positive refusal
-- ================================================================

record RecoverHistoryMove : Set₁ where
  constructor mkRecoverHistoryMove
  field
    gateChecked  : Set
    mergeSafe    : Set
    provenanceOk : Set

admissibleRecoverHistoryMove : RecoverHistoryMove → Set
admissibleRecoverHistoryMove h =
  RecoverHistoryMove.gateChecked h
  × RecoverHistoryMove.mergeSafe h
  × RecoverHistoryMove.provenanceOk h

admissibleRecoverHistoryMove_intro :
  (h : RecoverHistoryMove)
  → RecoverHistoryMove.gateChecked h
  → RecoverHistoryMove.mergeSafe h
  → RecoverHistoryMove.provenanceOk h
  → admissibleRecoverHistoryMove h
admissibleRecoverHistoryMove_intro _ hg hm hp = hg , hm , hp

admitRecoverInbound : RecoverHistoryMove → Set
admitRecoverInbound = admissibleRecoverHistoryMove

kleisliRecoverPositiveRefuseNotSilent : ¬ (evaluateRecoverOperation rsyncTheater ≡ admitted)
kleisliRecoverPositiveRefuseNotSilent ()
