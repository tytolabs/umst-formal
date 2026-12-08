-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}

-- |
-- Module      : UMST.UrgeNoWorkLost
-- Description : LiquidHaskell twin of Lean/Urge/NoWorkLost.lean.
--
-- BP II §1 NO-WORK-LOST prime invariant: every admitted change remains
-- reachable from at least one replica after any reachability-preserving
-- operation; orphaning is positively refused.

module UMST.UrgeNoWorkLost
  ( AdmittedChange (..)
  , ReplicaReachability (..)
  , UrgeOperationKind (..)
  , UrgeOperation (..)
  , OrphanRefusal (..)
  , elemInt
  , clearReplicas
  , reachableFromSomeReplica
  , applyOperation
  , orphansAdmittedChange
  , noWorkLost
  , noWorkLostInvariant
  , refuseOrphan
  , fixtureChange
  , fixtureReplicaA
  , fixtureReplicaB
  , fixtureCatalog
  , fixturePreservingOp
  , fixtureOrphaningOp
  , fixtureClearedCatalog
  , refuseOrphan_positive
  , preservingOp_identity
  , noWorkLost_preservingOp
  , noWorkLostInvariant_preservingOp
  , noWorkLost_iff_not_orphan
  , fixture_reachable
  , fixture_noWorkLost_preserving
  , fixture_orphaning_clears_catalog
  , fixture_orphan_after_bad_op
  ) where

type Proof = ()

{-@ data AdmittedChange = AdmittedChange
      { acChangeId  :: Int
      , acContentId :: Int
      , acCommitId  :: Int
      } @-}
data AdmittedChange = AdmittedChange
  { acChangeId  :: Int
  , acContentId :: Int
  , acCommitId  :: Int
  } deriving (Eq, Show)

{-@ data ReplicaReachability = ReplicaReachability
      { rrReplicaId    :: Int
      , rrReachableIds :: [Int]
      } @-}
data ReplicaReachability = ReplicaReachability
  { rrReplicaId    :: Int
  , rrReachableIds :: [Int]
  } deriving (Eq, Show)

{-@ reflect elemInt @-}
elemInt :: Int -> [Int] -> Bool
elemInt _ []     = False
elemInt x (y:ys) = x == y || elemInt x ys

{-@ reflect reachableFromSomeReplica @-}
reachableFromSomeReplica :: AdmittedChange -> [ReplicaReachability] -> Bool
reachableFromSomeReplica _ []     = False
reachableFromSomeReplica c (ReplicaReachability _ ids : rs) =
  elemInt (acChangeId c) ids || reachableFromSomeReplica c rs

data UrgeOperationKind
  = OpSync
  | OpReconcile
  | OpTransport
  | OpRefuseHold
  deriving (Eq, Show)

{-@ data UrgeOperation = UrgeOperation
      { uoKind                  :: UrgeOperationKind
      , uoPreservesReachability :: Bool
      } @-}
data UrgeOperation = UrgeOperation
  { uoKind                  :: UrgeOperationKind
  , uoPreservesReachability :: Bool
  } deriving (Eq, Show)

{-@ reflect clearReplicas @-}
clearReplicas :: [ReplicaReachability] -> [ReplicaReachability]
clearReplicas []     = []
clearReplicas (r:rs) = ReplicaReachability (rrReplicaId r) [] : clearReplicas rs

{-@ reflect applyOperation @-}
applyOperation :: [ReplicaReachability] -> UrgeOperation -> [ReplicaReachability]
applyOperation replicas op =
  if uoPreservesReachability op then replicas else clearReplicas replicas

{-@ reflect orphansAdmittedChange @-}
orphansAdmittedChange :: AdmittedChange -> [ReplicaReachability] -> Bool
orphansAdmittedChange c post = not (reachableFromSomeReplica c post)

{-@ reflect noWorkLost @-}
noWorkLost :: AdmittedChange -> [ReplicaReachability] -> [ReplicaReachability] -> UrgeOperation -> Bool
noWorkLost c pre post _op =
  not (reachableFromSomeReplica c pre) || reachableFromSomeReplica c post

{-@ reflect noWorkLostInvariant @-}
noWorkLostInvariant :: AdmittedChange -> [ReplicaReachability] -> UrgeOperation -> Bool
noWorkLostInvariant c replicas op =
  noWorkLost c replicas (applyOperation replicas op) op

{-@ data OrphanRefusal = OrphanRefusal { orChangeId :: Int } @-}
data OrphanRefusal = OrphanRefusal
  { orChangeId :: Int
  } deriving (Eq, Show)

{-@ reflect refuseOrphan @-}
refuseOrphan :: Int -> OrphanRefusal
refuseOrphan cid = OrphanRefusal cid

{-@ refuseOrphan_positive :: cid:Int -> { v:() | orChangeId (refuseOrphan cid) = cid } @-}
refuseOrphan_positive :: Int -> Proof
refuseOrphan_positive _ = ()

{-@ preservingOp_identity
      :: replicas:[ReplicaReachability]
      -> op:{ op:UrgeOperation | uoPreservesReachability op }
      -> { v:() | applyOperation replicas op = replicas }
@-}
preservingOp_identity :: [ReplicaReachability] -> UrgeOperation -> Proof
preservingOp_identity _ _ = ()

{-@ noWorkLost_preservingOp
      :: c:AdmittedChange
      -> replicas:{ replicas:[ReplicaReachability] | reachableFromSomeReplica c replicas }
      -> op:{ op:UrgeOperation | uoPreservesReachability op }
      -> { v:() | reachableFromSomeReplica c (applyOperation replicas op) }
@-}
noWorkLost_preservingOp
  :: AdmittedChange -> [ReplicaReachability] -> UrgeOperation -> Proof
noWorkLost_preservingOp _ _ _ = ()

{-@ noWorkLostInvariant_preservingOp
      :: c:AdmittedChange
      -> replicas:[ReplicaReachability]
      -> op:{ op:UrgeOperation | uoPreservesReachability op }
      -> { v:() | noWorkLostInvariant c replicas op }
@-}
noWorkLostInvariant_preservingOp
  :: AdmittedChange -> [ReplicaReachability] -> UrgeOperation -> Proof
noWorkLostInvariant_preservingOp _ _ _ = ()

{-@ noWorkLost_iff_not_orphan
      :: c:AdmittedChange
      -> pre:[ReplicaReachability]
      -> post:[ReplicaReachability]
      -> op:UrgeOperation
      -> { v:() | noWorkLost c pre post op <=> (not (reachableFromSomeReplica c pre) || not (orphansAdmittedChange c post)) }
@-}
noWorkLost_iff_not_orphan
  :: AdmittedChange -> [ReplicaReachability] -> [ReplicaReachability] -> UrgeOperation -> Proof
noWorkLost_iff_not_orphan _ _ _ _ = ()

{-@ reflect fixtureChange @-}
fixtureChange :: AdmittedChange
fixtureChange = AdmittedChange 101 5381 7

{-@ reflect fixtureReplicaA @-}
fixtureReplicaA :: ReplicaReachability
fixtureReplicaA = ReplicaReachability 1 [101, 102]

{-@ reflect fixtureReplicaB @-}
fixtureReplicaB :: ReplicaReachability
fixtureReplicaB = ReplicaReachability 2 [202]

{-@ reflect fixtureCatalog @-}
fixtureCatalog :: [ReplicaReachability]
fixtureCatalog = [fixtureReplicaA, fixtureReplicaB]

{-@ reflect fixturePreservingOp @-}
fixturePreservingOp :: UrgeOperation
fixturePreservingOp = UrgeOperation OpSync True

{-@ reflect fixtureOrphaningOp @-}
fixtureOrphaningOp :: UrgeOperation
fixtureOrphaningOp = UrgeOperation OpReconcile False

{-@ fixture_reachable :: { v:() | reachableFromSomeReplica fixtureChange fixtureCatalog } @-}
fixture_reachable :: Proof
fixture_reachable = ()

{-@ fixture_noWorkLost_preserving
      :: { v:() | noWorkLostInvariant fixtureChange fixtureCatalog fixturePreservingOp }
@-}
fixture_noWorkLost_preserving :: Proof
fixture_noWorkLost_preserving = ()

{-@ reflect fixtureClearedCatalog @-}
fixtureClearedCatalog :: [ReplicaReachability]
fixtureClearedCatalog = [ReplicaReachability 1 [], ReplicaReachability 2 []]

{-@ fixture_orphaning_clears_catalog
      :: { v:() | applyOperation fixtureCatalog fixtureOrphaningOp = fixtureClearedCatalog }
@-}
fixture_orphaning_clears_catalog :: Proof
fixture_orphaning_clears_catalog = ()

{-@ clearReplicas_orphans
      :: c:AdmittedChange
      -> rs:[ReplicaReachability]
      -> { v:() | not (reachableFromSomeReplica c (clearReplicas rs)) }
@-}
clearReplicas_orphans :: AdmittedChange -> [ReplicaReachability] -> Proof
clearReplicas_orphans _ []     = ()
clearReplicas_orphans c (_:rs) = clearReplicas_orphans c rs

{-@ fixture_orphan_after_bad_op
      :: { v:() | orphansAdmittedChange fixtureChange (applyOperation fixtureCatalog fixtureOrphaningOp) }
@-}
fixture_orphan_after_bad_op :: Proof
fixture_orphan_after_bad_op = clearReplicas_orphans fixtureChange fixtureCatalog
