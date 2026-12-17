(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import QArith Lqa.

Open Scope Q_scope.

(** Instance Faithfulness (FORMAL-INSTANCE-FAITHFULNESS-NON-INCREASING-ERROR):
    Coq twin of Lean/InstanceFaithfulness.lean. *)

(** 1. instance_faithfulness.conditioning_non_increasing *)
Theorem conditioning_non_increasing :
  forall divBefore ig : Q,
    0 <= ig -> divBefore - ig <= divBefore.
Proof.
  intros divBefore ig Hig. lra.
Qed.

(** 2. instance_faithfulness.divergence_nonneg *)
Theorem divergence_nonneg :
  forall divBefore ig : Q,
    ig <= divBefore -> 0 <= divBefore - ig.
Proof.
  intros divBefore ig Hb. lra.
Qed.

(** 3. instance_faithfulness.observation_bit_cost_floor *)
Theorem observation_bit_cost_floor :
  forall nBits kTln2 cost : Q,
    0 <= nBits -> 0 <= kTln2 -> nBits * kTln2 <= cost ->
    0 <= nBits * kTln2 /\ 0 <= cost.
Proof.
  intros nBits kTln2 cost Hn Hkt Hc.
  assert (Hp : 0 <= nBits * kTln2) by (apply Qmult_le_0_compat; assumption).
  split; lra.
Qed.

(** 4. instance_faithfulness.sequential_updates_monotone *)
Theorem sequential_updates_monotone :
  forall div0 ig1 ig2 : Q,
    0 <= ig1 -> 0 <= ig2 ->
    div0 - ig1 - ig2 <= div0 - ig1 /\ div0 - ig1 <= div0.
Proof.
  intros div0 ig1 ig2 H1 H2. split; lra.
Qed.
