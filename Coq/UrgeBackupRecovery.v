(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(** Twin of Lean/Urge/BackupRecovery.lean: a backup recovery is a typed morphism to a target replica, admitted only
    under an admitting conjunct, a merge-safe certificate, intact provenance and an Excitement selection, each other
    case a typed refusal; a blind copy (rsync theater) is refused, and the morphism's witness keeps the snapshot's ucrs
    stamp. Zero Axiom, Parameter or open proof obligations. *)

From Stdlib Require Import QArith Bool.
Require Import UMSTFormal.Concrete.Gate.

Inductive BackupReplicaClass : Type := forgePrimary | darwinScratch | offlineLuks.

Definition replicaEgressEmpty (c : BackupReplicaClass) : bool :=
  match c with offlineLuks | darwinScratch => true | forgePrimary => false end.

Record BackupUcrsStamp : Type := mkBackupUcrsStamp { seq : nat; wallHasT : bool }.
Record BackupMergeSafeCert : Type := mkBackupMergeSafeCert { mergeSafe : bool }.
Record BackupRecoverySnapshot : Type := mkBackupRecoverySnapshot {
  snapshotId : nat; head : ThermodynamicState; ucrs : BackupUcrsStamp; mergeSafeCert : BackupMergeSafeCert;
  provenanceIntact : bool; replica : BackupReplicaClass }.
Record BackupRecoveryWitness : Type := mkBackupRecoveryWitness {
  wUcrs : BackupUcrsStamp; wMergeSafeCert : BackupMergeSafeCert; wProvenanceIntact : bool }.
Record BackupRecoveryMorphism : Type := mkBackupRecoveryMorphism {
  sourceSnapshot : BackupRecoverySnapshot; toReplica : BackupReplicaClass; witness : BackupRecoveryWitness;
  excitementSelected : bool }.

Inductive BackupRecoveryRefusal : Type :=
  | rsyncTheaterRefusedR (snapshotId : nat) | gateRejected (seq : nat) | mergeUnsafe (snapshotId : nat)
  | provenanceLoss (snapshotId : nat) | replicaClassMismatch.
Inductive BackupRecoveryVerdict : Type := morphismOk | rsyncTheaterRefused | inadmissible.

Record BackupAdmissibilityConjunct : Type :=
  mkBackupConjunct { gateOk : bool; conjunctMergeSafe : bool; excitementPreserves : bool }.
Definition backupConjunctAdmits (c : BackupAdmissibilityConjunct) : bool :=
  gateOk c && conjunctMergeSafe c && excitementPreserves c.

Definition evaluateBackupRecoveryOperation (isRsyncTheater : bool) : BackupRecoveryVerdict :=
  if isRsyncTheater then rsyncTheaterRefused else morphismOk.

Theorem backupRecovery_morphism_ok_when_not_rsync : evaluateBackupRecoveryOperation false = morphismOk.
Proof. reflexivity. Qed.

Definition witnessFromSnapshot (s : BackupRecoverySnapshot) : BackupRecoveryWitness :=
  mkBackupRecoveryWitness (ucrs s) (mergeSafeCert s) (provenanceIntact s).

Definition applyBackupRecoveryMorphism (s : BackupRecoverySnapshot) (to : BackupReplicaClass)
  (c : BackupAdmissibilityConjunct) (selected : bool) : BackupRecoveryMorphism + BackupRecoveryRefusal :=
  if negb (backupConjunctAdmits c) then inr (gateRejected (seq (ucrs s)))
  else if negb (mergeSafe (mergeSafeCert s)) then inr (mergeUnsafe (snapshotId s))
  else if negb (provenanceIntact s) then inr (provenanceLoss (snapshotId s))
  else if negb selected then inr (provenanceLoss (snapshotId s))
  else inl (mkBackupRecoveryMorphism s to (witnessFromSnapshot s) selected).

Definition backupFixtureState : ThermodynamicState := mkState 2400 0 0 0.
Definition backupFixtureUcrs : BackupUcrsStamp := mkBackupUcrsStamp 7 true.
Definition backupFixtureMergeSafe : BackupMergeSafeCert := mkBackupMergeSafeCert true.
Definition backupFixtureSnapshot : BackupRecoverySnapshot :=
  mkBackupRecoverySnapshot 1 backupFixtureState backupFixtureUcrs backupFixtureMergeSafe true forgePrimary.
Definition backupFixtureConjunct : BackupAdmissibilityConjunct := mkBackupConjunct true true true.

Theorem backupFixture_apply_morphism_ok :
  applyBackupRecoveryMorphism backupFixtureSnapshot offlineLuks backupFixtureConjunct true =
    inl (mkBackupRecoveryMorphism backupFixtureSnapshot offlineLuks (witnessFromSnapshot backupFixtureSnapshot) true).
Proof. reflexivity. Qed.

Theorem backupFixture_witness_preserves_ucrs : wUcrs (witnessFromSnapshot backupFixtureSnapshot) = backupFixtureUcrs.
Proof. reflexivity. Qed.

Theorem backup_recovery_positive_refuse_not_silent : evaluateBackupRecoveryOperation true <> morphismOk.
Proof. discriminate. Qed.
