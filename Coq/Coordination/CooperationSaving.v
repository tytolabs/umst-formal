(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ===================================================================== *)
(*  UMST-Formal: Coordination/CooperationSaving.v                         *)
(*                                                                        *)
(*  Twin of Lean/Coordination/CooperationSaving.lean: cooperation saving  *)
(*  derived from the erase case of SecondLaw over the reals.              *)
(*  Zero unproved obligations.                                            *)
(* ===================================================================== *)

From Stdlib Require Import Reals Lra.
Require Import UMSTFormal.Process.
Require Import UMSTFormal.ConditionalInformation.

Open Scope R_scope.

Definition separateFloor (T hA hB : R) : R := kB * T * (hA + hB).
Definition gluedFloor (T hAB : R) : R := kB * T * hAB.
Definition savingFloor (T hA hB hAB : R) : R := kB * T * mutualInformation hA hB hAB.

(** Classical subadditivity from I(A; B) >= 0: H(A, B) <= H(A) + H(B). *)
Theorem joint_erasure_sub_additive (hA hB hAB : R) :
  0 <= mutualInformation hA hB hAB -> hAB <= hA + hB.
Proof.
  unfold mutualInformation. lra.
Qed.

(** Symmetric upper bound: H(A) <= H(A, B) gives I(A; B) <= H(B). *)
Theorem mutualInformation_le_entropyY (hA hB hAB : R) :
  hA <= hAB -> mutualInformation hA hB hAB <= hB.
Proof.
  unfold mutualInformation. lra.
Qed.

(** Positive saving iff shared information: for T > 0, 0 < savingFloor <-> 0 < I(A; B). *)
Theorem savingFloor_pos_iff (T hA hB hAB : R) :
  0 < T ->
  (0 < savingFloor T hA hB hAB <-> 0 < mutualInformation hA hB hAB).
Proof.
  intro hT.
  assert (hkT : 0 < kB * T) by (apply Rmult_lt_0_compat; [exact kB_pos | exact hT]).
  unfold savingFloor. split; intro h; nra.
Qed.

(** Glued floor saving: the glued floor equals separateFloor - savingFloor,
    and the saving lies in [0, k_B T min(H(A), H(B))]. *)
Theorem glued_floor_saving (T hA hB hAB : R) :
  0 < T ->
  0 <= mutualInformation hA hB hAB ->
  mutualInformation hA hB hAB <= hA ->
  mutualInformation hA hB hAB <= hB ->
  gluedFloor T hAB = separateFloor T hA hB - savingFloor T hA hB hAB /\
  0 <= savingFloor T hA hB hAB /\
  savingFloor T hA hB hAB <= kB * T * Rmin hA hB.
Proof.
  intros hT hmi hleA hleB.
  assert (hkT : 0 < kB * T) by (apply Rmult_lt_0_compat; [exact kB_pos | exact hT]).
  split; [unfold gluedFloor, separateFloor, savingFloor, mutualInformation; ring |].
  split.
  - unfold savingFloor. apply Rmult_le_pos; lra.
  - unfold savingFloor. apply Rmult_le_compat_l; [lra |].
    apply Rmin_glb; assumption.
Qed.

(** Joint erasure second law: H(A, B) <= W_AB / T gives gluedFloor T hAB <= k_B * W_AB. *)
Theorem joint_erasure_secondLaw (T W_AB hAB : R) :
  0 < T ->
  hAB <= W_AB / T ->
  gluedFloor T hAB <= kB * W_AB.
Proof.
  intros hT hAB_sl.
  unfold gluedFloor.
  assert (h1 : T * hAB <= W_AB).
  { assert (hT0 : T <> 0) by lra.
    apply Rmult_le_compat_l with (r := T) in hAB_sl; [| lra].
    replace (T * (W_AB / T)) with W_AB in hAB_sl by (field; exact hT0).
    exact hAB_sl. }
  pose proof kB_pos as hk.
  nra.
Qed.

(** Coordination saving from the erase case: no group saves more than its shared
    information plus separate excesses over the Landauer floors pay for. *)
Theorem coordinationSaving_secondLaw (T W_A W_B W_AB hA hB hAB : R) :
  0 < T ->
  hA <= W_A / T ->
  hB <= W_B / T ->
  hAB <= W_AB / T ->
  let excessA := kB * W_A - kB * T * hA in
  let excessB := kB * W_B - kB * T * hB in
  0 <= excessA /\ 0 <= excessB /\
  kB * W_A + kB * W_B - kB * W_AB <= excessA + excessB + savingFloor T hA hB hAB.
Proof.
  intros hT hA_sl hB_sl hAB_sl excessA excessB.
  assert (hJA : kB * T * hA <= kB * W_A) by (apply joint_erasure_secondLaw; assumption).
  assert (hJB : kB * T * hB <= kB * W_B) by (apply joint_erasure_secondLaw; assumption).
  assert (hJAB : kB * T * hAB <= kB * W_AB) by (apply joint_erasure_secondLaw; assumption).
  subst excessA excessB. unfold savingFloor, mutualInformation.
  split; [lra |]. split; [lra |]. nra.
Qed.

Definition netCooperationSaving (e uses sharedBits exchangedBits : R) : R :=
  uses * (sharedBits * e) - exchangedBits * e.

(** Amortised cooperation: net saving = e * (uses * I - b), positive iff b < uses * I,
    and non-positive for a single use whenever I <= b. *)
Theorem cooperation_amortised (e uses sharedBits exchangedBits : R) :
  0 < e ->
  netCooperationSaving e uses sharedBits exchangedBits = e * (uses * sharedBits - exchangedBits) /\
  (0 < netCooperationSaving e uses sharedBits exchangedBits <-> exchangedBits < uses * sharedBits) /\
  (uses = 1 -> sharedBits <= exchangedBits ->
    netCooperationSaving e uses sharedBits exchangedBits <= 0).
Proof.
  intro he.
  assert (heq : netCooperationSaving e uses sharedBits exchangedBits =
                e * (uses * sharedBits - exchangedBits)) by (unfold netCooperationSaving; ring).
  split; [exact heq |].
  split.
  - rewrite heq. split; intro h; nra.
  - intros hu hle. rewrite heq, hu. nra.
Qed.
