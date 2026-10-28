-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- Twin of Lean/Urge/GeometricMemory.lean, Coq/UrgeGeometricMemory.v and Agda/UrgeGeometricMemory.agda: a history
-- object's identity is geometric when it is its SDF fingerprint and not a host id; a host id without a fingerprint is
-- no geometric identity, and the payload-only fixture is refused. Each theorem is a LiquidHaskell proof (checked when
-- the cabal library liquid-twins builds); the two identity claims (Props in Lean, Coq and Agda) are carried as their
-- decided values.
module UMST.UrgeGeometricMemory
  ( HistoryId (..)
  , geometricIdentity
  , payloadOnly
  , host_id_not_geometric
  , payload_only_refused
  ) where

-- | A history object's identity claims: a host id and an SDF fingerprint.
{-@ data HistoryId = HistoryId {hostId :: Bool, sdfFingerprint :: Bool} @-}
data HistoryId = HistoryId {hostId :: Bool, sdfFingerprint :: Bool}
  deriving (Eq, Show)

{-@ reflect geometricIdentity @-}
geometricIdentity :: HistoryId -> Bool
geometricIdentity h = sdfFingerprint h && not (hostId h)

{-@ host_id_not_geometric
      :: h:HistoryId -> {_:() | hostId h} -> {_:() | not (sdfFingerprint h)} -> { not (geometricIdentity h) } @-}
host_id_not_geometric :: HistoryId -> () -> () -> ()
host_id_not_geometric _ _ _ = ()

{-@ reflect payloadOnly @-}
payloadOnly :: HistoryId
payloadOnly = HistoryId True False

{-@ payload_only_refused :: { not (geometricIdentity payloadOnly) } @-}
payload_only_refused :: ()
payload_only_refused = host_id_not_geometric payloadOnly () ()
