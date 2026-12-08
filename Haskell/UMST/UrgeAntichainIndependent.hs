-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}

-- |
-- Module      : UMST.UrgeAntichainIndependent
-- Description : LiquidHaskell twin of Lean/Urge/AntichainIndependent.lean.
--
-- §22.2 prefix conflict graph independent set: Urge witnesses independent
-- sets and composes Excitement selection; never forks greedy allocate.

module UMST.UrgeAntichainIndependent
  ( AntichainWritePath (..)
  , ConflictCell (..)
  , ConflictEdge (..)
  , ConflictGraph (..)
  , IndependentSetVerdict (..)
  , AntichainIndependentRefusal (..)
  , AntichainIndependentVerdict (..)
  , AntichainAdmissibilityConjunct (..)
  , IndependentSetResult (..)
  , AntichainHistoryMove (..)
  , antichainConjunctAdmits
  , antichainPathsConflictSingle
  , pathConflictsWithList
  , antichainPathsConflict
  , canonicalConflictEdge
  , elemNat
  , edgeHitsSelected
  , isIndependentSet
  , validateIndependentSet
  , admitAntichainMember
  , evaluateAntichainOperation
  , aiPathZoneA
  , aiPathZoneAX
  , aiPathZoneAY
  , aiFixtureAccept
  , aiFixtureRefuseA
  , aiFixtureRefuseB
  , aiFixtureEdge01
  , aiFixtureEdge02
  , aiFixtureEdge12
  , aiFixtureGraph
  , aiFixtureConjunct
  , aiSelZero
  , aiSelZeroOne
  , admissibleAntichainIndependent
  , evaluateAntichainOperation_forkRefused
  , evaluateAntichainOperation_witnessAdmit
  , aiFixture_acceptOnlyIndependent
  , aiFixture_acceptRefuseA_conflicts
  , aiFixture_acceptRefuseB_conflicts
  , aiFixture_pathsConflict_acceptA
  , aiFixture_notIndependentPair
  , aiFixture_conjunctAdmits
  , admissibleAntichainIndependent_intro
  , antichainIndependent_positiveRefuseNotSilent
  ) where

type Proof = ()

{-@ data AntichainWritePath = AntichainWritePath { awpZone :: Int, awpSuffix :: Int } @-}
data AntichainWritePath = AntichainWritePath
  { awpZone   :: Int
  , awpSuffix :: Int
  } deriving (Eq, Show)

{-@ data ConflictCell = ConflictCell { ccId :: Int, ccWriteSet :: [AntichainWritePath] } @-}
data ConflictCell = ConflictCell
  { ccId       :: Int
  , ccWriteSet :: [AntichainWritePath]
  } deriving (Eq, Show)

{-@ data ConflictEdge = ConflictEdge { ceLeft :: Int, ceRight :: Int } @-}
data ConflictEdge = ConflictEdge
  { ceLeft  :: Int
  , ceRight :: Int
  } deriving (Eq, Show)

{-@ data ConflictGraph = ConflictGraph { cgNodes :: [Int], cgEdges :: [ConflictEdge] } @-}
data ConflictGraph = ConflictGraph
  { cgNodes :: [Int]
  , cgEdges :: [ConflictEdge]
  } deriving (Eq, Show)

data IndependentSetVerdict = ISAdmit
  deriving (Eq, Show)

data AntichainIndependentRefusal
  = AIRForkAllocateRefused
  | AIRSecondArgminRefused
  | AIRNotIndependentSet
  | AIRConflictingNeighbor
  | AIRGreedyMisTheater
  deriving (Eq, Show)

data AntichainIndependentVerdict
  = AIVIndependentAdmit
  | AIVForkAllocateRefused
  | AIVGreedyMisRefused
  | AIVSecondArgminRefused
  deriving (Eq, Show)

{-@ data AntichainAdmissibilityConjunct = AntichainAdmissibilityConjunct
      { aacIndependentOk       :: Bool
      , aacNoForkAllocate      :: Bool
      , aacExcitementPreserves :: Bool
      } @-}
data AntichainAdmissibilityConjunct = AntichainAdmissibilityConjunct
  { aacIndependentOk       :: Bool
  , aacNoForkAllocate      :: Bool
  , aacExcitementPreserves :: Bool
  } deriving (Eq, Show)

{-@ reflect antichainConjunctAdmits @-}
antichainConjunctAdmits :: AntichainAdmissibilityConjunct -> Bool
antichainConjunctAdmits (AntichainAdmissibilityConjunct i nf exc) = i && nf && exc

{-@ reflect antichainPathsConflictSingle @-}
antichainPathsConflictSingle :: AntichainWritePath -> AntichainWritePath -> Bool
antichainPathsConflictSingle (AntichainWritePath z1 _) (AntichainWritePath z2 _) = z1 == z2

{-@ reflect pathConflictsWithList @-}
pathConflictsWithList :: AntichainWritePath -> [AntichainWritePath] -> Bool
pathConflictsWithList _ []       = False
pathConflictsWithList p (q : qs) = antichainPathsConflictSingle p q || pathConflictsWithList p qs

{-@ reflect antichainPathsConflict @-}
antichainPathsConflict :: [AntichainWritePath] -> [AntichainWritePath] -> Bool
antichainPathsConflict [] _            = False
antichainPathsConflict (p : ps) right  = pathConflictsWithList p right || antichainPathsConflict ps right

{-@ reflect canonicalConflictEdge @-}
canonicalConflictEdge :: Int -> Int -> ConflictEdge
canonicalConflictEdge a b = if b < a then ConflictEdge b a else ConflictEdge a b

{-@ reflect elemNat @-}
elemNat :: Int -> [Int] -> Bool
elemNat _ []       = False
elemNat x (y : ys) = x == y || elemNat x ys

{-@ reflect edgeHitsSelected @-}
edgeHitsSelected :: ConflictEdge -> [Int] -> Bool
edgeHitsSelected (ConflictEdge l r) selected = elemNat l selected && elemNat r selected

{-@ reflect isIndependentSet @-}
isIndependentSet :: [ConflictEdge] -> [Int] -> Bool
isIndependentSet [] _              = True
isIndependentSet (e : es) selected = not (edgeHitsSelected e selected) && isIndependentSet es selected

data IndependentSetResult
  = ISOk IndependentSetVerdict
  | ISErr AntichainIndependentRefusal
  deriving (Eq, Show)

{-@ reflect validateIndependentSet @-}
validateIndependentSet :: ConflictGraph -> [Int] -> IndependentSetResult
validateIndependentSet (ConflictGraph _ edges) selected =
  if isIndependentSet edges selected then ISOk ISAdmit else ISErr AIRNotIndependentSet

{-@ reflect admitAntichainMember @-}
admitAntichainMember :: ConflictCell -> ConflictCell -> IndependentSetResult
admitAntichainMember (ConflictCell _ ws1) (ConflictCell _ ws2) =
  if antichainPathsConflict ws1 ws2 then ISErr AIRConflictingNeighbor else ISOk ISAdmit

{-@ reflect evaluateAntichainOperation @-}
evaluateAntichainOperation :: Bool -> AntichainIndependentVerdict
evaluateAntichainOperation True  = AIVForkAllocateRefused
evaluateAntichainOperation False = AIVIndependentAdmit

{-@ evaluateAntichainOperation_forkRefused :: { v:() | evaluateAntichainOperation True = AIVForkAllocateRefused } @-}
evaluateAntichainOperation_forkRefused :: Proof
evaluateAntichainOperation_forkRefused = ()

{-@ evaluateAntichainOperation_witnessAdmit :: { v:() | evaluateAntichainOperation False = AIVIndependentAdmit } @-}
evaluateAntichainOperation_witnessAdmit :: Proof
evaluateAntichainOperation_witnessAdmit = ()

{-@ reflect aiPathZoneA @-}
aiPathZoneA :: AntichainWritePath
aiPathZoneA = AntichainWritePath 1 0

{-@ reflect aiPathZoneAX @-}
aiPathZoneAX :: AntichainWritePath
aiPathZoneAX = AntichainWritePath 1 1

{-@ reflect aiPathZoneAY @-}
aiPathZoneAY :: AntichainWritePath
aiPathZoneAY = AntichainWritePath 1 2

{-@ reflect aiFixtureAccept @-}
aiFixtureAccept :: ConflictCell
aiFixtureAccept = ConflictCell 0 [aiPathZoneA]

{-@ reflect aiFixtureRefuseA @-}
aiFixtureRefuseA :: ConflictCell
aiFixtureRefuseA = ConflictCell 1 [aiPathZoneAX]

{-@ reflect aiFixtureRefuseB @-}
aiFixtureRefuseB :: ConflictCell
aiFixtureRefuseB = ConflictCell 2 [aiPathZoneAY]

{-@ reflect aiFixtureEdge01 @-}
aiFixtureEdge01 :: ConflictEdge
aiFixtureEdge01 = canonicalConflictEdge 0 1

{-@ reflect aiFixtureEdge02 @-}
aiFixtureEdge02 :: ConflictEdge
aiFixtureEdge02 = canonicalConflictEdge 0 2

{-@ reflect aiFixtureEdge12 @-}
aiFixtureEdge12 :: ConflictEdge
aiFixtureEdge12 = canonicalConflictEdge 1 2

{-@ reflect aiFixtureGraph @-}
aiFixtureGraph :: ConflictGraph
aiFixtureGraph = ConflictGraph [0, 1, 2] [aiFixtureEdge01, aiFixtureEdge02, aiFixtureEdge12]

{-@ reflect aiFixtureConjunct @-}
aiFixtureConjunct :: AntichainAdmissibilityConjunct
aiFixtureConjunct = AntichainAdmissibilityConjunct True True True

{-@ reflect aiSelZero @-}
aiSelZero :: [Int]
aiSelZero = [0]

{-@ reflect aiSelZeroOne @-}
aiSelZeroOne :: [Int]
aiSelZeroOne = [0, 1]

{-@ aiFixture_acceptOnlyIndependent :: { v:() | validateIndependentSet aiFixtureGraph aiSelZero = ISOk ISAdmit } @-}
aiFixture_acceptOnlyIndependent :: Proof
aiFixture_acceptOnlyIndependent = ()

{-@ aiFixture_acceptRefuseA_conflicts :: { v:() | admitAntichainMember aiFixtureAccept aiFixtureRefuseA = ISErr AIRConflictingNeighbor } @-}
aiFixture_acceptRefuseA_conflicts :: Proof
aiFixture_acceptRefuseA_conflicts = ()

{-@ aiFixture_acceptRefuseB_conflicts :: { v:() | admitAntichainMember aiFixtureAccept aiFixtureRefuseB = ISErr AIRConflictingNeighbor } @-}
aiFixture_acceptRefuseB_conflicts :: Proof
aiFixture_acceptRefuseB_conflicts = ()

{-@ aiFixture_pathsConflict_acceptA :: { v:() | antichainPathsConflict (ccWriteSet aiFixtureAccept) (ccWriteSet aiFixtureRefuseA) } @-}
aiFixture_pathsConflict_acceptA :: Proof
aiFixture_pathsConflict_acceptA = ()

{-@ aiFixture_notIndependentPair :: { v:() | validateIndependentSet aiFixtureGraph aiSelZeroOne = ISErr AIRNotIndependentSet } @-}
aiFixture_notIndependentPair :: Proof
aiFixture_notIndependentPair = ()

{-@ aiFixture_conjunctAdmits :: { v:() | antichainConjunctAdmits aiFixtureConjunct } @-}
aiFixture_conjunctAdmits :: Proof
aiFixture_conjunctAdmits = ()

{-@ data AntichainHistoryMove = AntichainHistoryMove
      { ahmIndependentOk       :: Bool
      , ahmNoForkAllocate      :: Bool
      , ahmExcitementPreserves :: Bool
      } @-}
data AntichainHistoryMove = AntichainHistoryMove
  { ahmIndependentOk       :: Bool
  , ahmNoForkAllocate      :: Bool
  , ahmExcitementPreserves :: Bool
  } deriving (Eq, Show)

{-@ reflect admissibleAntichainIndependent @-}
admissibleAntichainIndependent :: AntichainHistoryMove -> Bool
admissibleAntichainIndependent (AntichainHistoryMove i nf exc) = i && nf && exc

{-@ admissibleAntichainIndependent_intro
      :: h:{ h:AntichainHistoryMove | ahmIndependentOk h && ahmNoForkAllocate h && ahmExcitementPreserves h }
      -> { v:() | admissibleAntichainIndependent h }
@-}
admissibleAntichainIndependent_intro :: AntichainHistoryMove -> Proof
admissibleAntichainIndependent_intro _ = ()

{-@ antichainIndependent_positiveRefuseNotSilent :: { v:() | evaluateAntichainOperation True /= AIVIndependentAdmit } @-}
antichainIndependent_positiveRefuseNotSilent :: Proof
antichainIndependent_positiveRefuseNotSilent = ()
