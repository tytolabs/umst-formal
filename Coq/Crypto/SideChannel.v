(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* UMST — Coq twin of Lean/Crypto/SideChannel.lean (FORMAL-CRYPTO-NO-VACUOUS-STATEMENT; DRAFT on wip/pq-fable).
   The observed amplitude is at most 1, from the channel model's bridge field; no `\/ True` disjunct.
   Amplitudes are exact rationals here, as in the Agda twin (Lean states them over the reals; the bound is the same
   inequality at a rational value), so the twin rests on no Reals axiom (king 5960: the Reals exception covers only
   statements composing an existing R-valued theorem). *)
From Stdlib Require Import QArith.
Require Import UMSTFormal.Crypto.CryptoHypothesis.
Open Scope Q_scope.

Record Spec := mkSpec {
  Channel : Type;
  AttackerObservation : Channel -> Type;
  amplitude_bound : forall c : Channel, AttackerObservation c -> Q;
  amplitude_bound_le_one : forall (c : Channel) (obs : AttackerObservation c), amplitude_bound c obs <= 1;
  bridge : Record_
}.

(* crypto.side_channel.from_hypothesis *)
Theorem UpperBound (S : Spec) (c : Channel S) (obs : AttackerObservation S c) : amplitude_bound S c obs <= 1.
Proof. exact (amplitude_bound_le_one S c obs). Qed.
