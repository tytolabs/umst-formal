-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- Twin of Lean/Urge/GeometricMemory.lean: a history object's identity is geometric when it is its SDF fingerprint and
-- not a host id; a host id without a fingerprint is no geometric identity, and the payload-only fixture is refused.
-- No postulate.

module UrgeGeometricMemory where

open import Data.Empty using (⊥)
open import Data.Product using (_×_; _,_)
open import Data.Unit using (⊤; tt)
open import Relation.Nullary using (¬_)

-- A history object's identity claims: a host id and an SDF fingerprint.
record HistoryId : Set₁ where
  constructor mkHistoryId
  field
    hostId         : Set
    sdfFingerprint : Set
open HistoryId

geometricIdentity : HistoryId → Set
geometricIdentity h = sdfFingerprint h × ¬ hostId h

host-id-not-geometric : ∀ {h : HistoryId} → hostId h → ¬ sdfFingerprint h → ¬ geometricIdentity h
host-id-not-geometric _ hs (g , _) = hs g

payloadOnly : HistoryId
payloadOnly = mkHistoryId ⊤ ⊥

payload-only-refused : ¬ geometricIdentity payloadOnly
payload-only-refused = host-id-not-geometric {payloadOnly} tt (λ ())
