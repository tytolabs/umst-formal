-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# LANGUAGE CPP #-}
{-# LANGUAGE PackageImports #-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- Twin of Lean/Urge/BackupRecovery.lean, Coq/UrgeBackupRecovery.v and Agda/UrgeBackupRecovery.agda: a backup recovery
-- is a typed morphism to a target replica, admitted only under an admitting conjunct, a merge-safe certificate,
-- intact provenance and an Excitement selection, each other case a typed refusal; a blind copy (rsync theater) is
-- refused, and the morphism's witness keeps the snapshot's ucrs stamp. Each theorem is a LiquidHaskell proof (checked
-- when the cabal library liquid-twins builds); the morphism theorem holds at every snapshot whose conditions admit it,
-- Lean's fixture among them.
module UMST.UrgeBackupRecovery
  ( BackupReplicaClass (..)
  , BackupUcrsStamp (..)
  , BackupMergeSafeCert (..)
  , BackupRecoverySnapshot (..)
  , BackupRecoveryWitness (..)
  , BackupRecoveryMorphism (..)
  , BackupRecoveryRefusal (..)
  , BackupRecoveryVerdict (..)
  , BackupAdmissibilityConjunct (..)
  , replicaEgressEmpty
  , backupConjunctAdmits
  , evaluateBackupRecoveryOperation
  , witnessFromSnapshot
  , applyBackupRecoveryMorphism
  , backupFixtureState
  , backupFixtureUcrs
  , backupFixtureMergeSafe
  , backupFixtureSnapshot
  , backupFixtureConjunct
  , backupRecovery_morphism_ok_when_not_rsync
  , backupFixture_apply_morphism_ok
  , backupFixture_witness_preserves_ucrs
  , backup_recovery_positive_refuse_not_silent
  ) where

#ifdef LIQUID_TWINS
import "umst-formal" UMST.Concrete (ThermodynamicState (..))
#else
import UMST.Concrete (ThermodynamicState (..))
#endif

data BackupReplicaClass = ForgePrimary | DarwinScratch | OfflineLuks
  deriving (Eq, Show)

{-@ reflect replicaEgressEmpty @-}
replicaEgressEmpty :: BackupReplicaClass -> Bool
replicaEgressEmpty OfflineLuks = True
replicaEgressEmpty DarwinScratch = True
replicaEgressEmpty ForgePrimary = False

{-@ data BackupUcrsStamp = BackupUcrsStamp {stampSeq :: Int, wallHasT :: Bool} @-}
data BackupUcrsStamp = BackupUcrsStamp {stampSeq :: Int, wallHasT :: Bool}
  deriving (Eq, Show)

{-@ data BackupMergeSafeCert = BackupMergeSafeCert {mergeSafe :: Bool} @-}
data BackupMergeSafeCert = BackupMergeSafeCert {mergeSafe :: Bool}
  deriving (Eq, Show)

{-@ data BackupRecoverySnapshot = BackupRecoverySnapshot
      { snapshotId :: Int, snapshotHead :: ThermodynamicState, ucrs :: BackupUcrsStamp, mergeSafeCert :: BackupMergeSafeCert
      , provenanceIntact :: Bool, replica :: BackupReplicaClass } @-}
data BackupRecoverySnapshot = BackupRecoverySnapshot
  { snapshotId :: Int
  , snapshotHead :: ThermodynamicState
  , ucrs :: BackupUcrsStamp
  , mergeSafeCert :: BackupMergeSafeCert
  , provenanceIntact :: Bool
  , replica :: BackupReplicaClass
  }

{-@ data BackupRecoveryWitness = BackupRecoveryWitness
      {wUcrs :: BackupUcrsStamp, wMergeSafeCert :: BackupMergeSafeCert, wProvenanceIntact :: Bool} @-}
data BackupRecoveryWitness = BackupRecoveryWitness
  {wUcrs :: BackupUcrsStamp, wMergeSafeCert :: BackupMergeSafeCert, wProvenanceIntact :: Bool}
  deriving (Eq, Show)

{-@ data BackupRecoveryMorphism = BackupRecoveryMorphism
      { sourceSnapshot :: BackupRecoverySnapshot, toReplica :: BackupReplicaClass, witness :: BackupRecoveryWitness
      , excitementSelected :: Bool } @-}
data BackupRecoveryMorphism = BackupRecoveryMorphism
  { sourceSnapshot :: BackupRecoverySnapshot
  , toReplica :: BackupReplicaClass
  , witness :: BackupRecoveryWitness
  , excitementSelected :: Bool
  }

data BackupRecoveryRefusal
  = RsyncTheaterRefusedR Int
  | GateRejected Int
  | MergeUnsafe Int
  | ProvenanceLoss Int
  | ReplicaClassMismatch
  deriving (Eq, Show)

data BackupRecoveryVerdict = MorphismOk | RsyncTheaterRefused | Inadmissible
  deriving (Eq, Show)

{-@ data BackupAdmissibilityConjunct = BackupAdmissibilityConjunct
      {gateOk :: Bool, conjunctMergeSafe :: Bool, excitementPreserves :: Bool} @-}
data BackupAdmissibilityConjunct = BackupAdmissibilityConjunct
  {gateOk :: Bool, conjunctMergeSafe :: Bool, excitementPreserves :: Bool}
  deriving (Eq, Show)

{-@ reflect backupConjunctAdmits @-}
backupConjunctAdmits :: BackupAdmissibilityConjunct -> Bool
backupConjunctAdmits c = gateOk c && conjunctMergeSafe c && excitementPreserves c

{-@ reflect evaluateBackupRecoveryOperation @-}
evaluateBackupRecoveryOperation :: Bool -> BackupRecoveryVerdict
evaluateBackupRecoveryOperation isRsyncTheater = if isRsyncTheater then RsyncTheaterRefused else MorphismOk

{-@ backupRecovery_morphism_ok_when_not_rsync :: { evaluateBackupRecoveryOperation False == MorphismOk } @-}
backupRecovery_morphism_ok_when_not_rsync :: ()
backupRecovery_morphism_ok_when_not_rsync = ()

{-@ reflect witnessFromSnapshot @-}
witnessFromSnapshot :: BackupRecoverySnapshot -> BackupRecoveryWitness
witnessFromSnapshot s = BackupRecoveryWitness (ucrs s) (mergeSafeCert s) (provenanceIntact s)

-- | 'Left' is the morphism (Lean's Sum.inl), 'Right' the refusal.
{-@ reflect applyBackupRecoveryMorphism @-}
applyBackupRecoveryMorphism
  :: BackupRecoverySnapshot -> BackupReplicaClass -> BackupAdmissibilityConjunct -> Bool
  -> Either BackupRecoveryMorphism BackupRecoveryRefusal
applyBackupRecoveryMorphism s to c selected =
  if not (backupConjunctAdmits c)
    then Right (GateRejected (stampSeq (ucrs s)))
    else
      if not (mergeSafe (mergeSafeCert s))
        then Right (MergeUnsafe (snapshotId s))
        else
          if not (provenanceIntact s)
            then Right (ProvenanceLoss (snapshotId s))
            else
              if not selected
                then Right (ProvenanceLoss (snapshotId s))
                else Left (BackupRecoveryMorphism s to (witnessFromSnapshot s) selected)

-- | The fixture state ⟨2400, 0, 0, 0⟩ of Lean; the Haskell gate state's fifth leg, the maximum strength, is set to
-- the fixture's strength.
backupFixtureState :: ThermodynamicState
backupFixtureState = ThermodynamicState 2400 0 0 0 0

{-@ reflect backupFixtureUcrs @-}
backupFixtureUcrs :: BackupUcrsStamp
backupFixtureUcrs = BackupUcrsStamp 7 True

{-@ reflect backupFixtureMergeSafe @-}
backupFixtureMergeSafe :: BackupMergeSafeCert
backupFixtureMergeSafe = BackupMergeSafeCert True

backupFixtureSnapshot :: BackupRecoverySnapshot
backupFixtureSnapshot = BackupRecoverySnapshot 1 backupFixtureState backupFixtureUcrs backupFixtureMergeSafe True ForgePrimary

{-@ reflect backupFixtureConjunct @-}
backupFixtureConjunct :: BackupAdmissibilityConjunct
backupFixtureConjunct = BackupAdmissibilityConjunct True True True

-- | The recovery morphism to the offline LUKS replica is admitted at every merge-safe snapshot with intact
-- provenance (Lean's fixture snapshot among them).
{-@ backupFixture_apply_morphism_ok
      :: s:{BackupRecoverySnapshot | mergeSafe (mergeSafeCert s) && provenanceIntact s}
      -> { applyBackupRecoveryMorphism s OfflineLuks backupFixtureConjunct True
             == Left (BackupRecoveryMorphism s OfflineLuks (witnessFromSnapshot s) True) } @-}
backupFixture_apply_morphism_ok :: BackupRecoverySnapshot -> ()
backupFixture_apply_morphism_ok _ = ()

-- | The witness keeps the snapshot's ucrs stamp, at every snapshot (Lean's fixture among them).
{-@ backupFixture_witness_preserves_ucrs :: s:BackupRecoverySnapshot -> { wUcrs (witnessFromSnapshot s) == ucrs s } @-}
backupFixture_witness_preserves_ucrs :: BackupRecoverySnapshot -> ()
backupFixture_witness_preserves_ucrs _ = ()

{-@ backup_recovery_positive_refuse_not_silent :: { evaluateBackupRecoveryOperation True /= MorphismOk } @-}
backup_recovery_positive_refuse_not_silent :: ()
backup_recovery_positive_refuse_not_silent = ()
