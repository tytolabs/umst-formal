-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- Twin of Lean/Urge/BackupRecovery.lean: a backup recovery is a typed morphism to a target replica, admitted only under
-- an admitting conjunct, a merge-safe certificate, intact provenance and an Excitement selection, each other case a
-- typed refusal; a blind copy (rsync theater) is refused, and the morphism's witness keeps the snapshot's ucrs stamp.
-- No postulate.

module UrgeBackupRecovery where

open import Data.Bool using (Bool; true; false; not; _∧_; if_then_else_)
open import Data.Integer using (+_)
open import Data.Nat using (ℕ)
open import Data.Rational using (0ℚ; _/_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)

open import Concrete.Gate using (ThermodynamicState; mkState)

data BackupReplicaClass : Set where
  forgePrimary darwinScratch offlineLuks : BackupReplicaClass

replicaEgressEmpty : BackupReplicaClass → Bool
replicaEgressEmpty offlineLuks   = true
replicaEgressEmpty darwinScratch = true
replicaEgressEmpty forgePrimary  = false

record BackupUcrsStamp : Set where
  constructor mkBackupUcrsStamp
  field
    seq      : ℕ
    wallHasT : Bool
open BackupUcrsStamp

record BackupMergeSafeCert : Set where
  constructor mkBackupMergeSafeCert
  field mergeSafe : Bool
open BackupMergeSafeCert

record BackupRecoverySnapshot : Set where
  constructor mkBackupRecoverySnapshot
  field
    snapshotId       : ℕ
    head             : ThermodynamicState
    ucrs             : BackupUcrsStamp
    mergeSafeCert    : BackupMergeSafeCert
    provenanceIntact : Bool
    replica          : BackupReplicaClass
open BackupRecoverySnapshot

record BackupRecoveryWitness : Set where
  constructor mkBackupRecoveryWitness
  field
    wUcrs             : BackupUcrsStamp
    wMergeSafeCert    : BackupMergeSafeCert
    wProvenanceIntact : Bool
open BackupRecoveryWitness

record BackupRecoveryMorphism : Set where
  constructor mkBackupRecoveryMorphism
  field
    sourceSnapshot     : BackupRecoverySnapshot
    toReplica          : BackupReplicaClass
    witness            : BackupRecoveryWitness
    excitementSelected : Bool

data BackupRecoveryRefusal : Set where
  rsyncTheaterRefusedR gateRejected mergeUnsafe provenanceLoss : ℕ → BackupRecoveryRefusal
  replicaClassMismatch : BackupRecoveryRefusal

data BackupRecoveryVerdict : Set where
  morphismOk rsyncTheaterRefused inadmissible : BackupRecoveryVerdict

record BackupAdmissibilityConjunct : Set where
  constructor mkBackupConjunct
  field
    gateOk              : Bool
    conjunctMergeSafe   : Bool
    excitementPreserves : Bool
open BackupAdmissibilityConjunct

backupConjunctAdmits : BackupAdmissibilityConjunct → Bool
backupConjunctAdmits c = gateOk c ∧ conjunctMergeSafe c ∧ excitementPreserves c

evaluateBackupRecoveryOperation : Bool → BackupRecoveryVerdict
evaluateBackupRecoveryOperation isRsyncTheater = if isRsyncTheater then rsyncTheaterRefused else morphismOk

backupRecovery-morphism-ok-when-not-rsync : evaluateBackupRecoveryOperation false ≡ morphismOk
backupRecovery-morphism-ok-when-not-rsync = refl

witnessFromSnapshot : BackupRecoverySnapshot → BackupRecoveryWitness
witnessFromSnapshot s = mkBackupRecoveryWitness (ucrs s) (mergeSafeCert s) (provenanceIntact s)

applyBackupRecoveryMorphism : BackupRecoverySnapshot → BackupReplicaClass → BackupAdmissibilityConjunct → Bool →
  BackupRecoveryMorphism ⊎ BackupRecoveryRefusal
applyBackupRecoveryMorphism s to c selected =
  if not (backupConjunctAdmits c) then inj₂ (gateRejected (seq (ucrs s)))
  else if not (mergeSafe (mergeSafeCert s)) then inj₂ (mergeUnsafe (snapshotId s))
  else if not (provenanceIntact s) then inj₂ (provenanceLoss (snapshotId s))
  else if not selected then inj₂ (provenanceLoss (snapshotId s))
  else inj₁ (mkBackupRecoveryMorphism s to (witnessFromSnapshot s) selected)

backupFixtureState : ThermodynamicState
backupFixtureState = mkState (+ 2400 / 1) 0ℚ 0ℚ 0ℚ

backupFixtureUcrs : BackupUcrsStamp
backupFixtureUcrs = mkBackupUcrsStamp 7 true

backupFixtureMergeSafe : BackupMergeSafeCert
backupFixtureMergeSafe = mkBackupMergeSafeCert true

backupFixtureSnapshot : BackupRecoverySnapshot
backupFixtureSnapshot = mkBackupRecoverySnapshot 1 backupFixtureState backupFixtureUcrs backupFixtureMergeSafe true forgePrimary

backupFixtureConjunct : BackupAdmissibilityConjunct
backupFixtureConjunct = mkBackupConjunct true true true

backupFixture-apply-morphism-ok :
  applyBackupRecoveryMorphism backupFixtureSnapshot offlineLuks backupFixtureConjunct true ≡
    inj₁ (mkBackupRecoveryMorphism backupFixtureSnapshot offlineLuks (witnessFromSnapshot backupFixtureSnapshot) true)
backupFixture-apply-morphism-ok = refl

backupFixture-witness-preserves-ucrs : wUcrs (witnessFromSnapshot backupFixtureSnapshot) ≡ backupFixtureUcrs
backupFixture-witness-preserves-ucrs = refl

backup-recovery-positive-refuse-not-silent : evaluateBackupRecoveryOperation true ≢ morphismOk
backup-recovery-positive-refuse-not-silent ()
