-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}

-- |
-- Module      : UMST.UrgeReconcile
-- Description : LiquidHaskell twin of Lean/Urge/Reconcile.lean.
--
-- BP II §5.2 / §13.02 both-way union-preserving reconcile with typed
-- ContentConflict refusal when digests diverge on the same head id.

module UMST.UrgeReconcile
  ( Head (..)
  , StateSummary (..)
  , hasHeadId
  , advertises
  , headAgreesWithList
  , allAgreeForId
  , digestsAgree
  , inUnion
  , unionPreserving
  , headConflictsWithList
  , hasConflict
  , contentConflict
  , headPairsAgree
  , allPairsAgree
  , reconcileAdmissible
  , fixtureLeft
  , fixtureRight
  , fixtureConflictL
  , fixtureConflictR
  , unionPreserving_trivial
  , headConflict_blocks_pairAgree
  , listConflict_blocks_allAgree
  , contentConflict_not_admissible
  , fixture_union_preserving
  , fixture_conflict_refused
  , fixture_conflict_blocks_admit
  ) where

type Proof = ()

{-@ data Head = Head { headId :: Int, headDigest :: Int } @-}
data Head = Head
  { headId     :: Int
  , headDigest :: Int
  } deriving (Eq, Show)

{-@ data StateSummary = StateSummary { ssHeads :: [Head] } @-}
data StateSummary = StateSummary
  { ssHeads :: [Head]
  } deriving (Eq, Show)

{-@ reflect hasHeadId @-}
hasHeadId :: [Head] -> Int -> Bool
hasHeadId [] _ = False
hasHeadId (Head hid _ : hs) target = hid == target || hasHeadId hs target

{-@ reflect advertises @-}
advertises :: StateSummary -> Int -> Bool
advertises (StateSummary hs) target = hasHeadId hs target

{-@ reflect headAgreesWithList @-}
headAgreesWithList :: Head -> [Head] -> Int -> Bool
headAgreesWithList _ [] _ = True
headAgreesWithList (Head idL digL) (Head idR digR : rs) target =
  (not (idL == target && idR == target) || digL == digR)
  && headAgreesWithList (Head idL digL) rs target

{-@ reflect allAgreeForId @-}
allAgreeForId :: [Head] -> [Head] -> Int -> Bool
allAgreeForId [] _ _ = True
allAgreeForId (hL : ls) rs target =
  headAgreesWithList hL rs target && allAgreeForId ls rs target

{-@ reflect digestsAgree @-}
digestsAgree :: StateSummary -> StateSummary -> Int -> Bool
digestsAgree (StateSummary ls) (StateSummary rs) target =
  allAgreeForId ls rs target

{-@ reflect inUnion @-}
inUnion :: StateSummary -> StateSummary -> Int -> Bool
inUnion l r target = advertises l target || advertises r target

{-@ reflect unionPreserving @-}
unionPreserving :: StateSummary -> StateSummary -> Int -> Bool
unionPreserving l r target =
  (not (advertises l target) || inUnion l r target)
  && (not (advertises r target) || inUnion l r target)

{-@ unionPreserving_trivial
      :: l:StateSummary
      -> r:StateSummary
      -> target:Int
      -> { v:() | unionPreserving l r target }
@-}
unionPreserving_trivial :: StateSummary -> StateSummary -> Int -> Proof
unionPreserving_trivial _ _ _ = ()

{-@ reflect headConflictsWithList @-}
headConflictsWithList :: Head -> [Head] -> Int -> Bool
headConflictsWithList _ [] _ = False
headConflictsWithList (Head idL digL) (Head idR digR : rs) target =
  (idL == target && idR == target && digL /= digR)
  || headConflictsWithList (Head idL digL) rs target

{-@ reflect hasConflict @-}
hasConflict :: [Head] -> [Head] -> Int -> Bool
hasConflict [] _ _ = False
hasConflict (hL : ls) rs target =
  headConflictsWithList hL rs target || hasConflict ls rs target

{-@ reflect contentConflict @-}
contentConflict :: StateSummary -> StateSummary -> Int -> Bool
contentConflict (StateSummary ls) (StateSummary rs) target =
  hasConflict ls rs target

{-@ reflect headPairsAgree @-}
headPairsAgree :: Head -> [Head] -> Bool
headPairsAgree _ [] = True
headPairsAgree (Head idL digL) (Head idR digR : rs) =
  (idL /= idR || digL == digR) && headPairsAgree (Head idL digL) rs

{-@ reflect allPairsAgree @-}
allPairsAgree :: [Head] -> [Head] -> Bool
allPairsAgree [] _ = True
allPairsAgree (hL : ls) rs =
  headPairsAgree hL rs && allPairsAgree ls rs

{-@ reflect reconcileAdmissible @-}
reconcileAdmissible :: StateSummary -> StateSummary -> Bool
reconcileAdmissible (StateSummary ls) (StateSummary rs) =
  allPairsAgree ls rs

{-@ headConflict_blocks_pairAgree
      :: hL:Head
      -> rs:[Head]
      -> target:Int
      -> { v:() | headConflictsWithList hL rs target => not (headPairsAgree hL rs) }
@-}
headConflict_blocks_pairAgree :: Head -> [Head] -> Int -> Proof
headConflict_blocks_pairAgree _ [] _ = ()
headConflict_blocks_pairAgree hL (_ : rs) target =
  headConflict_blocks_pairAgree hL rs target

{-@ listConflict_blocks_allAgree
      :: ls:[Head]
      -> rs:[Head]
      -> target:Int
      -> { v:() | hasConflict ls rs target => not (allPairsAgree ls rs) }
@-}
listConflict_blocks_allAgree :: [Head] -> [Head] -> Int -> Proof
listConflict_blocks_allAgree [] _ _ = ()
listConflict_blocks_allAgree (hL : ls) rs target =
  if headConflictsWithList hL rs target then
    headConflict_blocks_pairAgree hL rs target
  else
    listConflict_blocks_allAgree ls rs target

{-@ contentConflict_not_admissible
      :: l:StateSummary
      -> r:StateSummary
      -> target:Int
      -> { v:() | contentConflict l r target => not (reconcileAdmissible l r) }
@-}
contentConflict_not_admissible :: StateSummary -> StateSummary -> Int -> Proof
contentConflict_not_admissible (StateSummary ls) (StateSummary rs) target =
  listConflict_blocks_allAgree ls rs target

{-@ reflect fixtureLeft @-}
fixtureLeft :: StateSummary
fixtureLeft = StateSummary [Head 1 10, Head 2 20]

{-@ reflect fixtureRight @-}
fixtureRight :: StateSummary
fixtureRight = StateSummary [Head 2 20, Head 3 30]

{-@ reflect fixtureConflictL @-}
fixtureConflictL :: StateSummary
fixtureConflictL = StateSummary [Head 1 1]

{-@ reflect fixtureConflictR @-}
fixtureConflictR :: StateSummary
fixtureConflictR = StateSummary [Head 1 9]

{-@ fixture_union_preserving :: target:Int -> { v:() | unionPreserving fixtureLeft fixtureRight target } @-}
fixture_union_preserving :: Int -> Proof
fixture_union_preserving target = unionPreserving_trivial fixtureLeft fixtureRight target

{-@ fixture_conflict_refused :: { v:() | contentConflict fixtureConflictL fixtureConflictR 1 } @-}
fixture_conflict_refused :: Proof
fixture_conflict_refused = ()

{-@ fixture_conflict_blocks_admit :: { v:() | not (reconcileAdmissible fixtureConflictL fixtureConflictR) } @-}
fixture_conflict_blocks_admit :: Proof
fixture_conflict_blocks_admit = contentConflict_not_admissible fixtureConflictL fixtureConflictR 1
