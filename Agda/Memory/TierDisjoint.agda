-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- UMST-Formal: Memory/TierDisjoint.agda
--
-- Twin of Lean/Memory/TierDisjoint.lean and Coq/Memory/TierDisjoint.v: the three memory tiers, their pairwise
-- disjoint entry sets and the promotion edges. An entry belongs to the tier its tag names; an ephemeral entry
-- persists to the device tier, a device entry federates only under an operator attestation, and every other pair
-- has no edge.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Memory.TierDisjoint where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans)
open import Relation.Nullary using (¬_)

data Tier : Set where
  ephemeral device federated : Tier

record Entry : Set where
  constructor mkEntry
  field tier : Tier

open Entry

-- The entry set of a tier: the entries whose tag is that tier.
InTier : Tier → Entry → Set
InTier t e = tier e ≡ t

-- The promotion edge from a tier to a tier, given the operator attestation.
promotes : Tier → Bool → Tier → Bool
promotes ephemeral _     device    = true
promotes device    true  federated = true
promotes _         _     _         = false

-- Entry sets of two distinct tiers share no entry.
tier-pairwise-disjoint : ∀ {a b} → a ≢ b → ∀ e → InTier a e → InTier b e → ⊥
tier-pairwise-disjoint ne e ha hb = ne (trans (sym ha) hb)

-- The ephemeral tier has no edge to itself; neither have the other two, whatever the attestation.
tier-same-no-edge : ∀ t a → promotes t a t ≡ false
tier-same-no-edge ephemeral a     = refl
tier-same-no-edge device    false = refl
tier-same-no-edge device    true  = refl
tier-same-no-edge federated a     = refl

-- An ephemeral entry has no edge to the federated tier, attested or not.
tier-ephemeral-federated-refused : ∀ a → promotes ephemeral a federated ≡ false
tier-ephemeral-federated-refused a = refl

-- A device entry has no edge to the federated tier without the attestation, and has one under it.
tier-device-federated-needs-attestation :
  promotes device false federated ≡ false × promotes device true federated ≡ true
tier-device-federated-needs-attestation = refl , refl

-- An ephemeral entry persists to the device tier.
tier-ephemeral-device-persists : ∀ a → promotes ephemeral a device ≡ true
tier-ephemeral-device-persists a = refl

-- The shared tier holds the entries tagged federated.
InSharedTier : Entry → Set
InSharedTier e = tier e ≡ federated

-- A device entry reaches the shared tier only through an operator-attested promotion.
OperatorAttestedPromotionFromLocal : Entry → Set
OperatorAttestedPromotionFromLocal e =
  tier e ≡ device × promotes device true federated ≡ true

-- A federated entry is not in the device tier: the shared tier and the device tier share no entry.
local-shared-disjoint-under-promotion : ∀ e → InSharedTier e → ¬ InTier device e
local-shared-disjoint-under-promotion e hsh hd with trans (sym hsh) hd
... | ()
