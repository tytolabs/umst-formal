-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}

-- |
-- Module      : UMST.UrgeKleisliRecover
-- Description : LiquidHaskell twin of Lean/Urge/KleisliRecover.lean.
--
-- Operator verb @recover@ as Kleisli arrow: MergeSafe witness, network egress
-- entity check, Excitement argmin gate, and positive refusal of rsync theater.

module UMST.UrgeKleisliRecover
  ( RecoverOperatorVerb (..)
  , NetworkEgressClass (..)
  , RecoverReplicaClass (..)
  , RecoverMergeSafeWitness (..)
  , RecoverUcrsStamp (..)
  , RecoverRecoverySnapshot (..)
  , RecoverRecoveryWitness (..)
  , KleisliGateKind (..)
  , RecoverKleisliArrow (..)
  , RecoverRecoveryMorphism (..)
  , RecoverVerdict (..)
  , RecoverRefusal (..)
  , RecoverVerbRow (..)
  , RecoverAdmissibilityConjunct (..)
  , RecoverOperationClass (..)
  , RecoverKleisliResult (..)
  , RecoverMorphismResult (..)
  , RecoverHistoryMove (..)
  , networkEgressAdmits
  , replicaEgressEmpty
  , classifyNetworkEgress
  , recoverMergeSafeAdmits
  , recoverVerbRowPin
  , recoverConjunctAdmits
  , evaluateRecoverOperation
  , witnessFromSnapshot
  , recoverArrowAdmissible
  , evaluateRecoverKleisli
  , applyRecoverRecoveryMorphism
  , recoverFixtureUcrs
  , recoverFixtureMergeSafe
  , recoverFixtureSnapshot
  , recoverFixtureConjunct
  , recoverFixtureAdmittedArrow
  , recoverFixtureMergeFailArrow
  , recoverFixtureEgressFailArrow
  , admissibleRecoverHistoryMove
  , admitRecoverInbound
  , recoverVerbRowMergeSafeRequired
  , recoverVerbRowExcitementRequired
  , recoverVerbRowEntityCheckEgress
  , recoverFixtureApplyMorphismOk
  , recoverFixtureAdmittedOk
  , recoverFixtureMergeSafeRefused
  , recoverFixtureEgressRefused
  , recoverClassifyOfflineLuksEgress
  , recoverFixtureWitnessPreservesUcrs
  , recoverArrowAdmissibleFixture
  , admissibleRecoverHistoryMove_intro
  , kleisliRecoverPositiveRefuseNotSilent
  ) where

type Proof = ()

data RecoverOperatorVerb = RVerbRecover
  deriving (Eq, Show)

data NetworkEgressClass
  = EgressEmpty
  | TailscaleAdmin
  | Undeclared
  deriving (Eq, Show)

{-@ reflect networkEgressAdmits @-}
networkEgressAdmits :: NetworkEgressClass -> Bool
networkEgressAdmits EgressEmpty    = True
networkEgressAdmits TailscaleAdmin = True
networkEgressAdmits Undeclared     = False

data RecoverReplicaClass
  = ForgePrimary
  | DarwinScratch
  | OfflineLuks
  deriving (Eq, Show)

{-@ reflect replicaEgressEmpty @-}
replicaEgressEmpty :: RecoverReplicaClass -> Bool
replicaEgressEmpty OfflineLuks   = True
replicaEgressEmpty DarwinScratch = True
replicaEgressEmpty ForgePrimary  = False

{-@ reflect classifyNetworkEgress @-}
classifyNetworkEgress :: RecoverReplicaClass -> NetworkEgressClass
classifyNetworkEgress c =
  if replicaEgressEmpty c then EgressEmpty else TailscaleAdmin

{-@ data RecoverMergeSafeWitness = RecoverMergeSafeWitness { rmswOk :: Bool } @-}
data RecoverMergeSafeWitness = RecoverMergeSafeWitness
  { rmswOk :: Bool
  } deriving (Eq, Show)

{-@ reflect recoverMergeSafeAdmits @-}
recoverMergeSafeAdmits :: RecoverMergeSafeWitness -> Bool
recoverMergeSafeAdmits (RecoverMergeSafeWitness ok) = ok

data RecoverUcrsStamp = RecoverUcrsStamp
  { rucrsSeq      :: Int
  , rucrsWallHasT :: Bool
  } deriving (Eq, Show)

{-@ data RecoverRecoverySnapshot = RecoverRecoverySnapshot
      { rrsSnapshotId       :: Int
      , rrsHeadDensity      :: Int
      , rrsUcrs             :: RecoverUcrsStamp
      , rrsMergeSafe        :: RecoverMergeSafeWitness
      , rrsProvenanceIntact :: Bool
      , rrsReplica          :: RecoverReplicaClass
      } @-}
data RecoverRecoverySnapshot = RecoverRecoverySnapshot
  { rrsSnapshotId       :: Int
  , rrsHeadDensity      :: Int
  , rrsUcrs             :: RecoverUcrsStamp
  , rrsMergeSafe        :: RecoverMergeSafeWitness
  , rrsProvenanceIntact :: Bool
  , rrsReplica          :: RecoverReplicaClass
  } deriving (Eq, Show)

{-@ data RecoverRecoveryWitness = RecoverRecoveryWitness
      { rrwUcrs             :: RecoverUcrsStamp
      , rrwMergeSafe        :: RecoverMergeSafeWitness
      , rrwProvenanceIntact :: Bool
      } @-}
data RecoverRecoveryWitness = RecoverRecoveryWitness
  { rrwUcrs             :: RecoverUcrsStamp
  , rrwMergeSafe        :: RecoverMergeSafeWitness
  , rrwProvenanceIntact :: Bool
  } deriving (Eq, Show)

data KleisliGateKind
  = GateExcitementArgmin
  | GateCheckBeforeSyncInbound
  | GateFrugalMiObservation
  deriving (Eq, Show)

{-@ data RecoverKleisliArrow = RecoverKleisliArrow
      { rkaVerb      :: RecoverOperatorVerb
      , rkaMergeSafe :: RecoverMergeSafeWitness
      , rkaEgress    :: NetworkEgressClass
      , rkaSnapshot  :: RecoverRecoverySnapshot
      } @-}
data RecoverKleisliArrow = RecoverKleisliArrow
  { rkaVerb      :: RecoverOperatorVerb
  , rkaMergeSafe :: RecoverMergeSafeWitness
  , rkaEgress    :: NetworkEgressClass
  , rkaSnapshot  :: RecoverRecoverySnapshot
  } deriving (Eq, Show)

data RecoverRecoveryMorphism = RecoverRecoveryMorphism
  { rrmFromSnapshot       :: RecoverRecoverySnapshot
  , rrmToReplica          :: RecoverReplicaClass
  , rrmWitness            :: RecoverRecoveryWitness
  , rrmExcitementSelected :: Bool
  } deriving (Eq, Show)

data RecoverVerdict
  = RVerdictAdmitted
  | RVerdictMergeSafeRefused
  | RVerdictNetworkEgressRefused
  | RVerdictRsyncTheaterRefused
  | RVerdictProductionWiredRefused
  | RVerdictExcitementResidue
  deriving (Eq, Show)

data RecoverRefusal
  = RRefMergeSafeRefused
  | RRefNetworkEgressRefused NetworkEgressClass
  | RRefRsyncTheaterRefused Int
  | RRefGateRejected Int
  | RRefProvenanceLoss Int
  | RRefProductionWiredRefused
  | RRefSecondArgminRefused
  | RRefWrongGate KleisliGateKind
  deriving (Eq, Show)

{-@ data RecoverVerbRow = RecoverVerbRow
      { rvrVerb               :: RecoverOperatorVerb
      , rvrKleisliGate        :: KleisliGateKind
      , rvrMergeSafeRequired  :: Bool
      , rvrExcitementRequired :: Bool
      , rvrEntityCheckEgress  :: Bool
      } @-}
data RecoverVerbRow = RecoverVerbRow
  { rvrVerb               :: RecoverOperatorVerb
  , rvrKleisliGate        :: KleisliGateKind
  , rvrMergeSafeRequired  :: Bool
  , rvrExcitementRequired :: Bool
  , rvrEntityCheckEgress  :: Bool
  } deriving (Eq, Show)

{-@ reflect recoverVerbRowPin @-}
recoverVerbRowPin :: RecoverVerbRow
recoverVerbRowPin =
  RecoverVerbRow RVerbRecover GateExcitementArgmin True True True

data RecoverAdmissibilityConjunct = RecoverAdmissibilityConjunct
  { racGateOk              :: Bool
  , racMergeSafe           :: Bool
  , racExcitementPreserves :: Bool
  , racEgressOk            :: Bool
  } deriving (Eq, Show)

{-@ reflect recoverConjunctAdmits @-}
recoverConjunctAdmits :: RecoverAdmissibilityConjunct -> Bool
recoverConjunctAdmits (RecoverAdmissibilityConjunct g ms exc eg) =
  g && ms && exc && eg

data RecoverOperationClass
  = OpTypedMorphism
  | OpRsyncTheater
  deriving (Eq, Show)

{-@ reflect evaluateRecoverOperation @-}
evaluateRecoverOperation :: RecoverOperationClass -> RecoverVerdict
evaluateRecoverOperation OpRsyncTheater  = RVerdictRsyncTheaterRefused
evaluateRecoverOperation OpTypedMorphism = RVerdictAdmitted

{-@ reflect witnessFromSnapshot @-}
witnessFromSnapshot :: RecoverRecoverySnapshot -> RecoverRecoveryWitness
witnessFromSnapshot (RecoverRecoverySnapshot _ _ u ms prov _) =
  RecoverRecoveryWitness u ms prov

{-@ reflect recoverArrowAdmissible @-}
recoverArrowAdmissible :: RecoverKleisliArrow -> Bool
recoverArrowAdmissible (RecoverKleisliArrow _ ms eg _) =
  recoverMergeSafeAdmits ms && networkEgressAdmits eg

data RecoverKleisliResult
  = KleisliOk RecoverVerdict
  | KleisliErr RecoverRefusal
  deriving (Eq, Show)

data RecoverMorphismResult
  = MorphismOk RecoverRecoveryMorphism
  | MorphismErr RecoverRefusal
  deriving (Eq, Show)

{-@ reflect evaluateRecoverKleisli @-}
evaluateRecoverKleisli :: RecoverKleisliArrow -> RecoverKleisliResult
evaluateRecoverKleisli (RecoverKleisliArrow _ ms eg _) =
  if not (recoverMergeSafeAdmits ms) then
    KleisliErr RRefMergeSafeRefused
  else if not (networkEgressAdmits eg) then
    KleisliErr (RRefNetworkEgressRefused eg)
  else
    KleisliOk RVerdictAdmitted

{-@ reflect applyRecoverRecoveryMorphism @-}
applyRecoverRecoveryMorphism
  :: RecoverRecoverySnapshot
  -> RecoverReplicaClass
  -> RecoverAdmissibilityConjunct
  -> Bool
  -> RecoverMorphismResult
applyRecoverRecoveryMorphism (RecoverRecoverySnapshot sid hd ucrs ms prov rep) toReplica conjunct excitementSelected =
  if not (recoverConjunctAdmits conjunct) then
    MorphismErr (RRefGateRejected (rucrsSeq ucrs))
  else if not (recoverMergeSafeAdmits ms) then
    MorphismErr RRefMergeSafeRefused
  else if not prov then
    MorphismErr (RRefProvenanceLoss sid)
  else if not excitementSelected then
    MorphismErr (RRefProvenanceLoss sid)
  else
    MorphismOk (RecoverRecoveryMorphism (RecoverRecoverySnapshot sid hd ucrs ms prov rep) toReplica (RecoverRecoveryWitness ucrs ms prov) excitementSelected)

{-@ recoverVerbRowMergeSafeRequired :: { v:() | rvrMergeSafeRequired recoverVerbRowPin } @-}
recoverVerbRowMergeSafeRequired :: Proof
recoverVerbRowMergeSafeRequired = ()

{-@ recoverVerbRowExcitementRequired :: { v:() | rvrExcitementRequired recoverVerbRowPin } @-}
recoverVerbRowExcitementRequired :: Proof
recoverVerbRowExcitementRequired = ()

{-@ recoverVerbRowEntityCheckEgress :: { v:() | rvrEntityCheckEgress recoverVerbRowPin } @-}
recoverVerbRowEntityCheckEgress :: Proof
recoverVerbRowEntityCheckEgress = ()

{-@ reflect recoverFixtureUcrs @-}
recoverFixtureUcrs :: RecoverUcrsStamp
recoverFixtureUcrs = RecoverUcrsStamp 7 True

{-@ reflect recoverFixtureMergeSafe @-}
recoverFixtureMergeSafe :: RecoverMergeSafeWitness
recoverFixtureMergeSafe = RecoverMergeSafeWitness True

{-@ reflect recoverFixtureSnapshot @-}
recoverFixtureSnapshot :: RecoverRecoverySnapshot
recoverFixtureSnapshot =
  RecoverRecoverySnapshot 1 2400 recoverFixtureUcrs recoverFixtureMergeSafe True ForgePrimary

{-@ reflect recoverFixtureConjunct @-}
recoverFixtureConjunct :: RecoverAdmissibilityConjunct
recoverFixtureConjunct = RecoverAdmissibilityConjunct True True True True

{-@ reflect recoverFixtureAdmittedArrow @-}
recoverFixtureAdmittedArrow :: RecoverKleisliArrow
recoverFixtureAdmittedArrow =
  RecoverKleisliArrow RVerbRecover recoverFixtureMergeSafe TailscaleAdmin recoverFixtureSnapshot

{-@ reflect recoverFixtureMergeFailArrow @-}
recoverFixtureMergeFailArrow :: RecoverKleisliArrow
recoverFixtureMergeFailArrow =
  RecoverKleisliArrow RVerbRecover (RecoverMergeSafeWitness False) EgressEmpty recoverFixtureSnapshot

{-@ reflect recoverFixtureEgressFailArrow @-}
recoverFixtureEgressFailArrow :: RecoverKleisliArrow
recoverFixtureEgressFailArrow =
  RecoverKleisliArrow RVerbRecover recoverFixtureMergeSafe Undeclared recoverFixtureSnapshot

{-@ recoverFixtureApplyMorphismOk
      :: { v:() | applyRecoverRecoveryMorphism recoverFixtureSnapshot OfflineLuks recoverFixtureConjunct True
             = MorphismOk (RecoverRecoveryMorphism recoverFixtureSnapshot OfflineLuks
                  (witnessFromSnapshot recoverFixtureSnapshot) True) }
@-}
recoverFixtureApplyMorphismOk :: Proof
recoverFixtureApplyMorphismOk = ()

{-@ recoverFixtureAdmittedOk
      :: { v:() | evaluateRecoverKleisli recoverFixtureAdmittedArrow = KleisliOk RVerdictAdmitted }
@-}
recoverFixtureAdmittedOk :: Proof
recoverFixtureAdmittedOk = ()

{-@ recoverFixtureMergeSafeRefused
      :: { v:() | evaluateRecoverKleisli recoverFixtureMergeFailArrow = KleisliErr RRefMergeSafeRefused }
@-}
recoverFixtureMergeSafeRefused :: Proof
recoverFixtureMergeSafeRefused = ()

{-@ recoverFixtureEgressRefused
      :: { v:() | evaluateRecoverKleisli recoverFixtureEgressFailArrow
             = KleisliErr (RRefNetworkEgressRefused Undeclared) }
@-}
recoverFixtureEgressRefused :: Proof
recoverFixtureEgressRefused = ()

{-@ recoverClassifyOfflineLuksEgress
      :: { v:() | classifyNetworkEgress OfflineLuks = EgressEmpty }
@-}
recoverClassifyOfflineLuksEgress :: Proof
recoverClassifyOfflineLuksEgress = ()

{-@ recoverFixtureWitnessPreservesUcrs
      :: { v:() | rrwUcrs (witnessFromSnapshot recoverFixtureSnapshot) = recoverFixtureUcrs }
@-}
recoverFixtureWitnessPreservesUcrs :: Proof
recoverFixtureWitnessPreservesUcrs = ()

{-@ recoverArrowAdmissibleFixture
      :: { v:() | recoverArrowAdmissible recoverFixtureAdmittedArrow }
@-}
recoverArrowAdmissibleFixture :: Proof
recoverArrowAdmissibleFixture = ()

{-@ data RecoverHistoryMove = RecoverHistoryMove
      { rhmGateChecked  :: Bool
      , rhmMergeSafe    :: Bool
      , rhmProvenanceOk :: Bool
      } @-}
data RecoverHistoryMove = RecoverHistoryMove
  { rhmGateChecked  :: Bool
  , rhmMergeSafe    :: Bool
  , rhmProvenanceOk :: Bool
  } deriving (Eq, Show)

{-@ reflect admissibleRecoverHistoryMove @-}
admissibleRecoverHistoryMove :: RecoverHistoryMove -> Bool
admissibleRecoverHistoryMove h =
  rhmGateChecked h && rhmMergeSafe h && rhmProvenanceOk h

{-@ reflect admitRecoverInbound @-}
admitRecoverInbound :: RecoverHistoryMove -> Bool
admitRecoverInbound h = admissibleRecoverHistoryMove h

{-@ admissibleRecoverHistoryMove_intro
      :: h:{ h:RecoverHistoryMove | rhmGateChecked h && rhmMergeSafe h && rhmProvenanceOk h }
      -> { v:() | admissibleRecoverHistoryMove h }
@-}
admissibleRecoverHistoryMove_intro :: RecoverHistoryMove -> Proof
admissibleRecoverHistoryMove_intro _ = ()

{-@ kleisliRecoverPositiveRefuseNotSilent
      :: { v:() | evaluateRecoverOperation OpRsyncTheater /= RVerdictAdmitted }
@-}
kleisliRecoverPositiveRefuseNotSilent :: Proof
kleisliRecoverPositiveRefuseNotSilent = ()
