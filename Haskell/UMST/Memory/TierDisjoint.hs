-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}

-- | Twin of Lean/Memory/TierDisjoint.lean, Coq/Memory/TierDisjoint.v and Agda/Memory/TierDisjoint.agda.
--
-- The three memory tiers, their pairwise disjoint entry sets and the promotion edges. An entry carries its tier at
-- the type level, so the entry set of a tier is the equality of tags. The promotion relation is a type family: an
-- ephemeral entry persists to the device tier, a device entry federates only under an operator attestation, and
-- every other pair has no edge. Every law is a term of a propositional equality type: a proof checked by GHC.
module UMST.Memory.TierDisjoint
  ( Tier (..)
  , Promotes
  , tierDisjoint
  , sameTierNoEdge
  , ephemeralFederatedRefused
  , deviceFederatedNeedsAttestation
  , deviceFederatedAttested
  , ephemeralDevicePersists
  , InSharedTier
  , OperatorAttestedPromotionFromLocal
  , localSharedDisjointUnderPromotion
  ) where

import Data.Type.Equality ((:~:) (..), sym, trans)
import Data.Void (Void)

-- | The three memory tiers.
data Tier = Ephemeral | Device | Federated

-- | The promotion edge from a tier to a tier, given the attestation flag of the operator.
type family Promotes (from :: Tier) (attested :: Bool) (to :: Tier) :: Bool where
  Promotes 'Ephemeral a 'Device = 'True
  Promotes 'Device 'True 'Federated = 'True
  Promotes f a t = 'False

-- | Entry sets of two distinct tiers share no entry: an entry tagged @t@ is in tier @a@ and in tier @b@ only when
-- @a = t = b@.
tierDisjoint :: (a :~: b -> Void) -> a :~: t -> b :~: t -> Void
tierDisjoint ne ha hb = ne (ha `trans` sym hb)

-- | The ephemeral tier has no edge to itself, whatever the attestation.
sameTierNoEdge :: Promotes 'Ephemeral a 'Ephemeral :~: 'False
sameTierNoEdge = Refl

-- | An ephemeral entry has no edge to the federated tier, attested or not.
ephemeralFederatedRefused :: Promotes 'Ephemeral a 'Federated :~: 'False
ephemeralFederatedRefused = Refl

-- | A device entry has no edge to the federated tier without the attestation.
deviceFederatedNeedsAttestation :: Promotes 'Device 'False 'Federated :~: 'False
deviceFederatedNeedsAttestation = Refl

-- | A device entry federates under the attestation.
deviceFederatedAttested :: Promotes 'Device 'True 'Federated :~: 'True
deviceFederatedAttested = Refl

-- | An ephemeral entry persists to the device tier.
ephemeralDevicePersists :: Promotes 'Ephemeral a 'Device :~: 'True
ephemeralDevicePersists = Refl

-- | The shared tier holds the entries tagged @Federated@.
type InSharedTier (t :: Tier) = t :~: 'Federated

-- | A device entry reaches the shared tier only through an operator-attested promotion.
type OperatorAttestedPromotionFromLocal (t :: Tier) =
  (t :~: 'Device, Promotes 'Device 'True 'Federated :~: 'True)

-- | A federated entry is not in the device tier: the shared tier and the device tier share no entry.
localSharedDisjointUnderPromotion :: InSharedTier t -> (t :~: 'Device -> Void)
localSharedDisjointUnderPromotion Refl h = case h of {}
