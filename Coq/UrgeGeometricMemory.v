(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(** Twin of Lean/Urge/GeometricMemory.lean: a history object's identity is geometric when it is its SDF fingerprint
    and not a host id; a host id without a fingerprint is no geometric identity, and the payload-only fixture is
    refused. Zero Axiom, Parameter or open proof obligations. *)

(** A history object's identity claims: a host id and an SDF fingerprint. *)
Record HistoryId : Type := mkHistoryId { hostId : Prop; sdfFingerprint : Prop }.

Definition geometricIdentity (h : HistoryId) : Prop := sdfFingerprint h /\ ~ hostId h.

Theorem host_id_not_geometric (h : HistoryId) (_ : hostId h) (hs : ~ sdfFingerprint h) : ~ geometricIdentity h.
Proof. intros [g _]. exact (hs g). Qed.

Definition payloadOnly : HistoryId := mkHistoryId True False.

Theorem payload_only_refused : ~ geometricIdentity payloadOnly.
Proof. apply (host_id_not_geometric payloadOnly I). intro f. exact f. Qed.
