(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ===================================================================== *)
(*  UMST-Formal: Memory/TierDisjoint.v                                    *)
(*                                                                        *)
(*  Twin of Lean/Memory/TierDisjoint.lean: the three memory tiers, their  *)
(*  pairwise disjoint entry sets and the promotion edges. An entry        *)
(*  belongs to the tier its tag names; an ephemeral entry persists to     *)
(*  the device tier, a device entry federates only under an operator      *)
(*  attestation, and every other pair has no edge. Zero Axiom / Admitted. *)
(* ===================================================================== *)

Inductive Tier : Type := Ephemeral | Device | Federated.

Record Entry : Type := mkEntry { tier : Tier }.

(** The entry set of a tier: the entries whose tag is that tier. *)
Definition inTier (t : Tier) (e : Entry) : Prop := tier e = t.

(** The promotion edge from a tier to a tier, given the operator attestation. *)
Definition promotes (from : Tier) (attested : bool) (to : Tier) : bool :=
  match from, attested, to with
  | Ephemeral, _, Device => true
  | Device, true, Federated => true
  | _, _, _ => false
  end.

(** Entry sets of two distinct tiers share no entry. *)
Theorem tier_pairwise_disjoint :
  forall a b : Tier, a <> b -> forall e : Entry, inTier a e -> inTier b e -> False.
Proof.
  intros a b Hab e Ha Hb. apply Hab. unfold inTier in *. rewrite <- Ha, <- Hb. reflexivity.
Qed.

(** A tier has no edge to itself, whatever the attestation. *)
Theorem tier_same_no_edge : forall (t : Tier) (a : bool), promotes t a t = false.
Proof. intros [] []; reflexivity. Qed.

(** An ephemeral entry has no edge to the federated tier, attested or not. *)
Theorem tier_ephemeral_federated_refused : forall a : bool, promotes Ephemeral a Federated = false.
Proof. intros []; reflexivity. Qed.

(** A device entry has no edge to the federated tier without the attestation, and has one under it. *)
Theorem tier_device_federated_needs_attestation :
  promotes Device false Federated = false /\ promotes Device true Federated = true.
Proof. split; reflexivity. Qed.

(** An ephemeral entry persists to the device tier. *)
Theorem tier_ephemeral_device_persists : forall a : bool, promotes Ephemeral a Device = true.
Proof. intros []; reflexivity. Qed.

(** The shared tier holds the entries tagged federated. *)
Definition in_shared_tier (e : Entry) : Prop := tier e = Federated.

(** A device entry reaches the shared tier only through an operator-attested promotion. *)
Definition operator_attested_promotion_from_local (e : Entry) : Prop :=
  tier e = Device /\ promotes Device true Federated = true.

(** A federated entry is not in the device tier: the shared tier and the device tier share no entry. *)
Theorem local_shared_disjoint_under_promotion :
  forall e : Entry, in_shared_tier e -> ~ inTier Device e.
Proof.
  intros e Hsh Hd. unfold in_shared_tier, inTier in *.
  rewrite Hsh in Hd. discriminate.
Qed.
