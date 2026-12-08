-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}

-- |
-- Module      : UMST.UrgeReplicaCoalgebra
-- Description : LiquidHaskell twin of Lean/Urge/ReplicaCoalgebra.lean.
--
-- §15.4 admissible replica coalgebra: node-0, node-1, forge, and luks are
-- distinct sample sections of one mesh sheaf (not XOR worlds), and offline
-- LUKS carries empty network egress.

module UMST.UrgeReplicaCoalgebra
  ( ReplicaClass (..)
  , ReplicaTag (..)
  , ReplicaMeshSheaf (..)
  , ReplicaSectionBundle (..)
  , EgressEndpoint (..)
  , ReplicaHistoryMove (..)
  , replicaClassTag
  , replicaClassesNotXor
  , node0SampleSection
  , node1SampleSection
  , forgeSampleSection
  , luksSampleSection
  , sampleSectionAt
  , replicaCoalgebraObserve
  , witnessReplicaSheaf
  , egressEmpty
  , egressTailscale
  , networkEgress
  , admissibleReplicaCoalgebra
  , replicaClassTag_node0_ne_node1
  , replicaClassTag_node0_ne_forge
  , replicaClassTag_node0_ne_luks
  , replicaClassTag_node1_ne_forge
  , replicaClassTag_node1_ne_luks
  , replicaClassTag_forge_ne_luks
  , replicaClassesNotXorHolds
  , replicaCoalgebraObserve_components
  , sampleSectionAt_node0
  , sampleSectionAt_node1
  , sampleSectionAt_forge
  , sampleSectionAt_luks
  , node0DoesNotCloseLuks
  , luks_network_egress_empty
  , node0_network_egress_tailscale
  , admissibleReplicaCoalgebra_intro
  ) where

type Proof = ()

data ReplicaClass
  = RCNode0
  | RCNode1
  | RCForge
  | RCLuks
  deriving (Eq, Show)

data ReplicaTag
  = TagNode0
  | TagNode1
  | TagForge
  | TagLuks
  deriving (Eq, Show)

{-@ reflect replicaClassTag @-}
replicaClassTag :: ReplicaClass -> ReplicaTag
replicaClassTag RCNode0 = TagNode0
replicaClassTag RCNode1 = TagNode1
replicaClassTag RCForge = TagForge
replicaClassTag RCLuks  = TagLuks

{-@ replicaClassTag_node0_ne_node1 :: { v:() | replicaClassTag RCNode0 /= replicaClassTag RCNode1 } @-}
replicaClassTag_node0_ne_node1 :: Proof
replicaClassTag_node0_ne_node1 = ()

{-@ replicaClassTag_node0_ne_forge :: { v:() | replicaClassTag RCNode0 /= replicaClassTag RCForge } @-}
replicaClassTag_node0_ne_forge :: Proof
replicaClassTag_node0_ne_forge = ()

{-@ replicaClassTag_node0_ne_luks :: { v:() | replicaClassTag RCNode0 /= replicaClassTag RCLuks } @-}
replicaClassTag_node0_ne_luks :: Proof
replicaClassTag_node0_ne_luks = ()

{-@ replicaClassTag_node1_ne_forge :: { v:() | replicaClassTag RCNode1 /= replicaClassTag RCForge } @-}
replicaClassTag_node1_ne_forge :: Proof
replicaClassTag_node1_ne_forge = ()

{-@ replicaClassTag_node1_ne_luks :: { v:() | replicaClassTag RCNode1 /= replicaClassTag RCLuks } @-}
replicaClassTag_node1_ne_luks :: Proof
replicaClassTag_node1_ne_luks = ()

{-@ replicaClassTag_forge_ne_luks :: { v:() | replicaClassTag RCForge /= replicaClassTag RCLuks } @-}
replicaClassTag_forge_ne_luks :: Proof
replicaClassTag_forge_ne_luks = ()

{-@ reflect replicaClassesNotXor @-}
replicaClassesNotXor :: Bool
replicaClassesNotXor =
  replicaClassTag RCNode0 /= replicaClassTag RCNode1
  && replicaClassTag RCNode0 /= replicaClassTag RCForge
  && replicaClassTag RCNode0 /= replicaClassTag RCLuks
  && replicaClassTag RCNode1 /= replicaClassTag RCForge
  && replicaClassTag RCNode1 /= replicaClassTag RCLuks
  && replicaClassTag RCForge /= replicaClassTag RCLuks

{-@ replicaClassesNotXorHolds :: { v:() | replicaClassesNotXor } @-}
replicaClassesNotXorHolds :: Proof
replicaClassesNotXorHolds = ()

{-@ data ReplicaMeshSheaf = ReplicaMeshSheaf
      { rmsNode0 :: Int
      , rmsNode1 :: Int
      , rmsForge :: Int
      , rmsLuks  :: Int
      } @-}
data ReplicaMeshSheaf = ReplicaMeshSheaf
  { rmsNode0 :: Int
  , rmsNode1 :: Int
  , rmsForge :: Int
  , rmsLuks  :: Int
  } deriving (Eq, Show)

{-@ reflect node0SampleSection @-}
node0SampleSection :: ReplicaMeshSheaf -> Int
node0SampleSection (ReplicaMeshSheaf n0 _ _ _) = n0

{-@ reflect node1SampleSection @-}
node1SampleSection :: ReplicaMeshSheaf -> Int
node1SampleSection (ReplicaMeshSheaf _ n1 _ _) = n1

{-@ reflect forgeSampleSection @-}
forgeSampleSection :: ReplicaMeshSheaf -> Int
forgeSampleSection (ReplicaMeshSheaf _ _ fg _) = fg

{-@ reflect luksSampleSection @-}
luksSampleSection :: ReplicaMeshSheaf -> Int
luksSampleSection (ReplicaMeshSheaf _ _ _ lk) = lk

{-@ reflect sampleSectionAt @-}
sampleSectionAt :: ReplicaClass -> ReplicaMeshSheaf -> Int
sampleSectionAt RCNode0 (ReplicaMeshSheaf n0 _ _ _) = n0
sampleSectionAt RCNode1 (ReplicaMeshSheaf _ n1 _ _) = n1
sampleSectionAt RCForge (ReplicaMeshSheaf _ _ fg _) = fg
sampleSectionAt RCLuks  (ReplicaMeshSheaf _ _ _ lk) = lk

{-@ data ReplicaSectionBundle = ReplicaSectionBundle
      { secNode0 :: Int
      , secNode1 :: Int
      , secForge :: Int
      , secLuks  :: Int
      } @-}
data ReplicaSectionBundle = ReplicaSectionBundle
  { secNode0 :: Int
  , secNode1 :: Int
  , secForge :: Int
  , secLuks  :: Int
  } deriving (Eq, Show)

{-@ reflect replicaCoalgebraObserve @-}
replicaCoalgebraObserve :: ReplicaMeshSheaf -> ReplicaSectionBundle
replicaCoalgebraObserve r =
  ReplicaSectionBundle
    (node0SampleSection r)
    (node1SampleSection r)
    (forgeSampleSection r)
    (luksSampleSection r)

{-@ replicaCoalgebraObserve_components
      :: r:ReplicaMeshSheaf
      -> { v:() | secNode0 (replicaCoalgebraObserve r) = node0SampleSection r
               && secNode1 (replicaCoalgebraObserve r) = node1SampleSection r
               && secForge (replicaCoalgebraObserve r) = forgeSampleSection r
               && secLuks  (replicaCoalgebraObserve r) = luksSampleSection r }
@-}
replicaCoalgebraObserve_components :: ReplicaMeshSheaf -> Proof
replicaCoalgebraObserve_components _ = ()

{-@ sampleSectionAt_node0 :: r:ReplicaMeshSheaf -> { v:() | sampleSectionAt RCNode0 r = node0SampleSection r } @-}
sampleSectionAt_node0 :: ReplicaMeshSheaf -> Proof
sampleSectionAt_node0 _ = ()

{-@ sampleSectionAt_node1 :: r:ReplicaMeshSheaf -> { v:() | sampleSectionAt RCNode1 r = node1SampleSection r } @-}
sampleSectionAt_node1 :: ReplicaMeshSheaf -> Proof
sampleSectionAt_node1 _ = ()

{-@ sampleSectionAt_forge :: r:ReplicaMeshSheaf -> { v:() | sampleSectionAt RCForge r = forgeSampleSection r } @-}
sampleSectionAt_forge :: ReplicaMeshSheaf -> Proof
sampleSectionAt_forge _ = ()

{-@ sampleSectionAt_luks :: r:ReplicaMeshSheaf -> { v:() | sampleSectionAt RCLuks r = luksSampleSection r } @-}
sampleSectionAt_luks :: ReplicaMeshSheaf -> Proof
sampleSectionAt_luks _ = ()

{-@ reflect witnessReplicaSheaf @-}
witnessReplicaSheaf :: ReplicaMeshSheaf
witnessReplicaSheaf = ReplicaMeshSheaf 1 2 3 4

{-@ node0DoesNotCloseLuks :: { v:() | node0SampleSection witnessReplicaSheaf /= luksSampleSection witnessReplicaSheaf } @-}
node0DoesNotCloseLuks :: Proof
node0DoesNotCloseLuks = ()

data EgressEndpoint = TailscaleAdmin
  deriving (Eq, Show)

{-@ reflect egressEmpty @-}
egressEmpty :: [EgressEndpoint]
egressEmpty = []

{-@ reflect egressTailscale @-}
egressTailscale :: [EgressEndpoint]
egressTailscale = [TailscaleAdmin]

{-@ reflect networkEgress @-}
networkEgress :: ReplicaClass -> [EgressEndpoint]
networkEgress RCLuks = egressEmpty
networkEgress _      = egressTailscale

{-@ luks_network_egress_empty :: { v:() | networkEgress RCLuks = egressEmpty } @-}
luks_network_egress_empty :: Proof
luks_network_egress_empty = ()

{-@ node0_network_egress_tailscale :: { v:() | networkEgress RCNode0 = egressTailscale } @-}
node0_network_egress_tailscale :: Proof
node0_network_egress_tailscale = ()

{-@ data ReplicaHistoryMove = ReplicaHistoryMove
      { rhmGateChecked  :: Bool
      , rhmMergeSafe    :: Bool
      , rhmProvenanceOk :: Bool
      } @-}
data ReplicaHistoryMove = ReplicaHistoryMove
  { rhmGateChecked  :: Bool
  , rhmMergeSafe    :: Bool
  , rhmProvenanceOk :: Bool
  } deriving (Eq, Show)

{-@ reflect admissibleReplicaCoalgebra @-}
admissibleReplicaCoalgebra :: ReplicaHistoryMove -> Bool
admissibleReplicaCoalgebra (ReplicaHistoryMove g ms prov) = g && ms && prov

{-@ admissibleReplicaCoalgebra_intro
      :: h:{ h:ReplicaHistoryMove | rhmGateChecked h && rhmMergeSafe h && rhmProvenanceOk h }
      -> { v:() | admissibleReplicaCoalgebra h }
@-}
admissibleReplicaCoalgebra_intro :: ReplicaHistoryMove -> Proof
admissibleReplicaCoalgebra_intro _ = ()
