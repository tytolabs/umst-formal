(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import QArith Lqa.
Require Import UMSTFormal.LoopHealing.
Require Import UMSTFormal.BarrierSubcycle.
Open Scope Q_scope.

Record StorageState : Type := mkStorageState {
  live_bytes      : Q;
  ephemeral_bytes : Q
}.

Definition reclaim_ephemeral (s : StorageState) (reclaimed : Q) : StorageState :=
  mkStorageState (live_bytes s) (ephemeral_bytes s - reclaimed).

Definition storage_cbf_barrier (free floor tMax tDisk : Q) : Q :=
  if Qle_bool (free - floor) (tMax - tDisk) then (free - floor) else (tMax - tDisk).

Theorem reclaim_preserves_live_work (s : StorageState) (reclaimed : Q)
    (hPos : 0 <= reclaimed) (hLe : reclaimed <= ephemeral_bytes s) :
    live_bytes (reclaim_ephemeral s reclaimed) == live_bytes s /\
    live_bytes s <= live_bytes (reclaim_ephemeral s reclaimed).
Proof.
  unfold reclaim_ephemeral; simpl.
  pose proof (heal_preserves_admitted_history (live_bytes s) 0 ltac:(lra)) as Hh.
  split; lra.
Qed.

Theorem reclaim_restores_cbf_barrier (free floor tMax tDisk margin reclaimed thermalGain : Q)
    (hBelow : storage_cbf_barrier free floor tMax tDisk < margin)
    (hRec : 0 < reclaimed) (hTh : 0 < thermalGain) :
    storage_cbf_barrier free floor tMax tDisk <
    storage_cbf_barrier (free + reclaimed) floor tMax (tDisk - thermalGain).
Proof.
  unfold storage_cbf_barrier.
  destruct (Qle_bool (free - floor) (tMax - tDisk)) eqn:E1;
  destruct (Qle_bool (free + reclaimed - floor) (tMax - (tDisk - thermalGain))) eqn:E2.
  - lra.
  - apply Qle_bool_iff in E1. lra.
  - destruct (Qlt_le_dec (tMax - tDisk) (free - floor)); [lra | apply Qle_bool_iff in q; rewrite q in E1; discriminate].
  - lra.
Qed.

Theorem reclaim_second_law_monotone (dRebuild dSavedStall : Q) :
    (dRebuild <= dSavedStall <-> dRebuild - dSavedStall <= 0) /\
    (dSavedStall < dRebuild -> ~ (dRebuild <= dSavedStall)).
Proof.
  split; [split; intro H; lra | intro Hlt; lra].
Qed.
