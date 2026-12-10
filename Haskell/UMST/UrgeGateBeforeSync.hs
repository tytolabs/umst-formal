-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}
-- |
-- LiquidHaskell twin of all 14 declarations of @Lean/Urge/GateBeforeSync.lean@
-- (4 predicates + 10 theorems).
module UMST.UrgeGateBeforeSync
  ( tickGateAdmissible
  , gateCheckBeforeSync
  , mergeSafeTick
  , excitementPreservesProvenance
  , admit
  , gateCheckBeforeSyncSound
  , gateCheckBeforeSyncComplete
  , gateCheckBeforeSyncIff
  , mergeSafeTickIntro
  , mergeSafeTickFromMergeSafe
  , admitIntro
  , admitGate
  , admitMergeSafe
  , admitExcitementPreservesProvenance
  , admitDecomposed
  ) where

-- | Predicate 1: Twin of @tickGateAdmissible@.
{-@ inline tickGateAdmissible @-}
{-@ tickGateAdmissible :: priorHead:{Int | 0 <= priorHead} -> postHead:Int -> Bool @-}
tickGateAdmissible :: Int -> Int -> Bool
tickGateAdmissible priorHead postHead = priorHead <= postHead

{-@ inline gateCheckBeforeSync @-}
gateCheckBeforeSync :: Int -> Int -> Bool
gateCheckBeforeSync priorHead postHead = priorHead <= postHead

-- | Predicate 2: Twin of @mergeSafeTick@.
{-@ inline mergeSafeTick @-}
{-@ mergeSafeTick :: localId:{Int | 0 <= localId} -> remoteId:Int -> localThm:Int -> remoteThm:Int -> Bool @-}
mergeSafeTick :: Int -> Int -> Int -> Int -> Bool
mergeSafeTick localId remoteId localThm remoteThm = localId == remoteId && localThm == remoteThm

-- | Predicate 3: Twin of @excitementPreservesProvenance@.
{-@ inline excitementPreservesProvenance @-}
{-@ excitementPreservesProvenance :: priorProv:{Int | 0 <= priorProv} -> postProv:Int -> Bool @-}
excitementPreservesProvenance :: Int -> Int -> Bool
excitementPreservesProvenance priorProv postProv = priorProv == postProv

-- | Predicate 4: Twin of @admit@.
{-@ inline admit @-}
{-@ admit
      :: priorHead:{Int | 0 <= priorHead} -> postHead:Int
      -> localId:{Int | 0 <= localId} -> remoteId:Int -> localThm:Int -> remoteThm:Int
      -> priorProv:{Int | 0 <= priorProv} -> postProv:Int -> Bool
@-}
admit :: Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Bool
admit priorHead postHead localId remoteId localThm remoteThm priorProv postProv =
  gateCheckBeforeSync priorHead postHead
    && mergeSafeTick localId remoteId localThm remoteThm
    && excitementPreservesProvenance priorProv postProv

-- | 1. Twin of @gateCheckBeforeSync_sound@.
{-@ gateCheckBeforeSyncSound
      :: priorHead:{Int | 0 <= priorHead} -> postHead:Int
      -> hg:{() | gateCheckBeforeSync priorHead postHead}
      -> { tickGateAdmissible priorHead postHead }
@-}
gateCheckBeforeSyncSound :: Int -> Int -> () -> ()
gateCheckBeforeSyncSound _ _ _ = ()

-- | 2. Twin of @gateCheckBeforeSync_complete@.
{-@ gateCheckBeforeSyncComplete
      :: priorHead:{Int | 0 <= priorHead} -> postHead:Int
      -> hg:{() | tickGateAdmissible priorHead postHead}
      -> { gateCheckBeforeSync priorHead postHead }
@-}
gateCheckBeforeSyncComplete :: Int -> Int -> () -> ()
gateCheckBeforeSyncComplete _ _ _ = ()

-- | 3. Twin of @gateCheckBeforeSync_iff@.
{-@ gateCheckBeforeSyncIff
      :: priorHead:{Int | 0 <= priorHead} -> postHead:Int
      -> { gateCheckBeforeSync priorHead postHead <=> tickGateAdmissible priorHead postHead }
@-}
gateCheckBeforeSyncIff :: Int -> Int -> ()
gateCheckBeforeSyncIff _ _ = ()

-- | 4. Twin of @mergeSafeTick_intro@.
{-@ mergeSafeTickIntro
      :: localId:{Int | 0 <= localId} -> remoteId:{Int | localId == remoteId}
      -> localThm:Int -> remoteThm:{Int | localThm == remoteThm}
      -> { mergeSafeTick localId remoteId localThm remoteThm }
@-}
mergeSafeTickIntro :: Int -> Int -> Int -> Int -> ()
mergeSafeTickIntro _ _ _ _ = ()

-- | 5. Twin of @mergeSafeTick_from_mergeSafe@.
{-@ mergeSafeTickFromMergeSafe
      :: t:Int
      -> localId:{Int | 0 <= localId} -> remoteId:{Int | localId == remoteId}
      -> localThm:{Int | localThm == t} -> remoteThm:{Int | remoteThm == t}
      -> { mergeSafeTick localId remoteId localThm remoteThm }
@-}
mergeSafeTickFromMergeSafe :: Int -> Int -> Int -> Int -> Int -> ()
mergeSafeTickFromMergeSafe _ _ _ _ _ = ()

-- | 6. Twin of @admit_intro@.
{-@ admitIntro
      :: priorHead:{Int | 0 <= priorHead} -> postHead:Int
      -> localId:{Int | 0 <= localId} -> remoteId:Int -> localThm:Int -> remoteThm:Int
      -> priorProv:{Int | 0 <= priorProv} -> postProv:Int
      -> hg:{() | gateCheckBeforeSync priorHead postHead}
      -> hm:{() | mergeSafeTick localId remoteId localThm remoteThm}
      -> hp:{() | excitementPreservesProvenance priorProv postProv}
      -> { admit priorHead postHead localId remoteId localThm remoteThm priorProv postProv }
@-}
admitIntro :: Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> () -> () -> () -> ()
admitIntro _ _ _ _ _ _ _ _ _ _ _ = ()

-- | 7. Twin of @admit_gate@.
{-@ admitGate
      :: priorHead:{Int | 0 <= priorHead} -> postHead:Int
      -> localId:{Int | 0 <= localId} -> remoteId:Int -> localThm:Int -> remoteThm:Int
      -> priorProv:{Int | 0 <= priorProv} -> postProv:Int
      -> ha:{() | admit priorHead postHead localId remoteId localThm remoteThm priorProv postProv}
      -> { gateCheckBeforeSync priorHead postHead }
@-}
admitGate :: Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> () -> ()
admitGate _ _ _ _ _ _ _ _ _ = ()

-- | 8. Twin of @admit_mergeSafe@.
{-@ admitMergeSafe
      :: priorHead:{Int | 0 <= priorHead} -> postHead:Int
      -> localId:{Int | 0 <= localId} -> remoteId:Int -> localThm:Int -> remoteThm:Int
      -> priorProv:{Int | 0 <= priorProv} -> postProv:Int
      -> ha:{() | admit priorHead postHead localId remoteId localThm remoteThm priorProv postProv}
      -> { mergeSafeTick localId remoteId localThm remoteThm }
@-}
admitMergeSafe :: Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> () -> ()
admitMergeSafe _ _ _ _ _ _ _ _ _ = ()

-- | 9. Twin of @admit_excitementPreservesProvenance@.
{-@ admitExcitementPreservesProvenance
      :: priorHead:{Int | 0 <= priorHead} -> postHead:Int
      -> localId:{Int | 0 <= localId} -> remoteId:Int -> localThm:Int -> remoteThm:Int
      -> priorProv:{Int | 0 <= priorProv} -> postProv:Int
      -> ha:{() | admit priorHead postHead localId remoteId localThm remoteThm priorProv postProv}
      -> { excitementPreservesProvenance priorProv postProv }
@-}
admitExcitementPreservesProvenance :: Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> () -> ()
admitExcitementPreservesProvenance _ _ _ _ _ _ _ _ _ = ()

-- | 10. Twin of @admit_decomposed@.
{-@ admitDecomposed
      :: priorHead:{Int | 0 <= priorHead} -> postHead:Int
      -> localId:{Int | 0 <= localId} -> remoteId:Int -> localThm:Int -> remoteThm:Int
      -> priorProv:{Int | 0 <= priorProv} -> postProv:Int
      -> hg:{() | tickGateAdmissible priorHead postHead}
      -> hm:{() | mergeSafeTick localId remoteId localThm remoteThm}
      -> hp:{() | excitementPreservesProvenance priorProv postProv}
      -> { admit priorHead postHead localId remoteId localThm remoteThm priorProv postProv }
@-}
admitDecomposed :: Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> () -> () -> () -> ()
admitDecomposed _ _ _ _ _ _ _ _ _ _ _ = ()
