-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}
{-@ LIQUID "--max-case-expand=6" @-}
-- |
-- LiquidHaskell twin of all 15 declarations of @Lean/Urge/ClosedLoopWitness.lean@.
module UMST.UrgeClosedLoopWitness
  ( Residue (..)
  , ResidueTag (..)
  , residueConstructorTag
  , noCandidatesTag
  , allInadmissibleTag
  , allExcludedByCBFTag
  , allExcludedByDECTag
  , untaggedConstantTag
  , noStrictImprovementTag
  , ClosedLoopResidueCounts (..)
  , countsZero
  , countsTotal
  , closedLoopResidueCountOf
  , incrementClosedLoopResidueCount
  , ObservedDeltaF (..)
  , observedDeltaF
  , observedDeltaFCompute
  , observedDeltaFEqCompute
  , ExcitementOccupancyFeedback (..)
  , ClosedLoopRefusal (..)
  , RefusalResult (..)
  , ClosedLoopStepVerdict (..)
  , SelectResult (..)
  , refuseClosedLoopF64DeltaF
  , refuseClosedLoopOpenLoopIsolation
  , JointThermoWitness (..)
  , closedLoopJointThermo
  , strictImprovement
  , closedLoopEmpty
  , fixtureStrictImprovementAccept
  , fixtureStrictImprovementRefuse
  , fixtureAcceptRecordsDelta
  , fixtureRefuseNoCandidates
  , refuseF64DeltaFPositive
  , refuseOpenLoopIsolationPositive
  ) where

import Data.Ratio (Ratio)

{-@ embed Ratio * as real @-}

data Residue
  = RNoCandidates
  | RAllInadmissible
  | RAllExcludedByCBF
  | RAllExcludedByDEC
  | RUntaggedConstant
  | RNoStrictImprovement
  deriving (Eq)

data ResidueTag
  = TagNoCandidates
  | TagAllInadmissible
  | TagAllExcludedByCBF
  | TagAllExcludedByDEC
  | TagUntaggedConstant
  | TagNoStrictImprovement
  deriving (Eq)

{-@ reflect residueConstructorTag @-}
residueConstructorTag :: Residue -> ResidueTag
residueConstructorTag RNoCandidates        = TagNoCandidates
residueConstructorTag RAllInadmissible     = TagAllInadmissible
residueConstructorTag RAllExcludedByCBF    = TagAllExcludedByCBF
residueConstructorTag RAllExcludedByDEC    = TagAllExcludedByDEC
residueConstructorTag RUntaggedConstant    = TagUntaggedConstant
residueConstructorTag RNoStrictImprovement = TagNoStrictImprovement

-- | Theorem 1: Twin of @noCandidates_tag@.
{-@ noCandidatesTag :: {v:Bool | v == True && residueConstructorTag RNoCandidates == TagNoCandidates} @-}
noCandidatesTag :: Bool
noCandidatesTag = residueConstructorTag RNoCandidates == TagNoCandidates

-- | Theorem 2: Twin of @allInadmissible_tag@.
{-@ allInadmissibleTag :: {v:Bool | v == True && residueConstructorTag RAllInadmissible == TagAllInadmissible} @-}
allInadmissibleTag :: Bool
allInadmissibleTag = residueConstructorTag RAllInadmissible == TagAllInadmissible

-- | Theorem 3: Twin of @allExcludedByCBF_tag@.
{-@ allExcludedByCBFTag :: {v:Bool | v == True && residueConstructorTag RAllExcludedByCBF == TagAllExcludedByCBF} @-}
allExcludedByCBFTag :: Bool
allExcludedByCBFTag = residueConstructorTag RAllExcludedByCBF == TagAllExcludedByCBF

-- | Theorem 4: Twin of @allExcludedByDEC_tag@.
{-@ allExcludedByDECTag :: {v:Bool | v == True && residueConstructorTag RAllExcludedByDEC == TagAllExcludedByDEC} @-}
allExcludedByDECTag :: Bool
allExcludedByDECTag = residueConstructorTag RAllExcludedByDEC == TagAllExcludedByDEC

-- | Theorem 5: Twin of @untaggedConstant_tag@.
{-@ untaggedConstantTag :: {v:Bool | v == True && residueConstructorTag RUntaggedConstant == TagUntaggedConstant} @-}
untaggedConstantTag :: Bool
untaggedConstantTag = residueConstructorTag RUntaggedConstant == TagUntaggedConstant

-- | Theorem 6: Twin of @noStrictImprovement_tag@.
{-@ noStrictImprovementTag :: {v:Bool | v == True && residueConstructorTag RNoStrictImprovement == TagNoStrictImprovement} @-}
noStrictImprovementTag :: Bool
noStrictImprovementTag = residueConstructorTag RNoStrictImprovement == TagNoStrictImprovement

{-@ data ClosedLoopResidueCounts = ClosedLoopResidueCounts
  { clrcNoCandidates        :: Int
  , clrcAllInadmissible     :: Int
  , clrcAllExcludedByCBF    :: Int
  , clrcAllExcludedByDEC    :: Int
  , clrcUntaggedConstant    :: Int
  , clrcNoStrictImprovement :: Int
  } @-}
data ClosedLoopResidueCounts = ClosedLoopResidueCounts
  { clrcNoCandidates        :: Int
  , clrcAllInadmissible     :: Int
  , clrcAllExcludedByCBF    :: Int
  , clrcAllExcludedByDEC    :: Int
  , clrcUntaggedConstant    :: Int
  , clrcNoStrictImprovement :: Int
  } deriving (Eq)

{-@ reflect countsZero @-}
countsZero :: ClosedLoopResidueCounts
countsZero = ClosedLoopResidueCounts 0 0 0 0 0 0

{-@ reflect countsTotal @-}
countsTotal :: ClosedLoopResidueCounts -> Int
countsTotal c =
  clrcNoCandidates c + clrcAllInadmissible c + clrcAllExcludedByCBF c +
  clrcAllExcludedByDEC c + clrcUntaggedConstant c + clrcNoStrictImprovement c

{-@ reflect closedLoopResidueCountOf @-}
closedLoopResidueCountOf :: ClosedLoopResidueCounts -> Residue -> Int
closedLoopResidueCountOf c RNoCandidates        = clrcNoCandidates c
closedLoopResidueCountOf c RAllInadmissible     = clrcAllInadmissible c
closedLoopResidueCountOf c RAllExcludedByCBF    = clrcAllExcludedByCBF c
closedLoopResidueCountOf c RAllExcludedByDEC    = clrcAllExcludedByDEC c
closedLoopResidueCountOf c RUntaggedConstant    = clrcUntaggedConstant c
closedLoopResidueCountOf c RNoStrictImprovement = clrcNoStrictImprovement c

{-@ reflect incrementClosedLoopResidueCount @-}
incrementClosedLoopResidueCount :: ClosedLoopResidueCounts -> Residue -> ClosedLoopResidueCounts
incrementClosedLoopResidueCount (ClosedLoopResidueCounts a b c d e f) RNoCandidates =
  ClosedLoopResidueCounts (a + 1) b c d e f
incrementClosedLoopResidueCount (ClosedLoopResidueCounts a b c d e f) RAllInadmissible =
  ClosedLoopResidueCounts a (b + 1) c d e f
incrementClosedLoopResidueCount (ClosedLoopResidueCounts a b c d e f) RAllExcludedByCBF =
  ClosedLoopResidueCounts a b (c + 1) d e f
incrementClosedLoopResidueCount (ClosedLoopResidueCounts a b c d e f) RAllExcludedByDEC =
  ClosedLoopResidueCounts a b c (d + 1) e f
incrementClosedLoopResidueCount (ClosedLoopResidueCounts a b c d e f) RUntaggedConstant =
  ClosedLoopResidueCounts a b c d (e + 1) f
incrementClosedLoopResidueCount (ClosedLoopResidueCounts a b c d e f) RNoStrictImprovement =
  ClosedLoopResidueCounts a b c d e (f + 1)

{-@ data ObservedDeltaF = ObservedDeltaF
  { odfSrc      :: Ratio Integer
  , odfObserved :: Ratio Integer
  } @-}
data ObservedDeltaF = ObservedDeltaF
  { odfSrc      :: Ratio Integer
  , odfObserved :: Ratio Integer
  } deriving (Eq)

{-@ inline observedDeltaF @-}
observedDeltaF :: ObservedDeltaF -> Ratio Integer
observedDeltaF d = odfObserved d - odfSrc d

{-@ inline observedDeltaFCompute @-}
observedDeltaFCompute :: Ratio Integer -> Ratio Integer -> Ratio Integer
observedDeltaFCompute src obs = obs - src

-- | Theorem 7: Twin of @observedDeltaF_eq_compute@.
{-@ observedDeltaFEqCompute :: d:ObservedDeltaF -> {v:Bool | v == True && observedDeltaF d == observedDeltaFCompute (odfSrc d) (odfObserved d)} @-}
observedDeltaFEqCompute :: ObservedDeltaF -> Bool
observedDeltaFEqCompute d = observedDeltaF d == observedDeltaFCompute (odfSrc d) (odfObserved d)

{-@ data ExcitementOccupancyFeedback = ExcitementOccupancyFeedback
  { eofResidueTotal       :: Int
  , eofDeltaFSteps        :: Int
  , eofOccupancySurrogate :: Int
  } @-}
data ExcitementOccupancyFeedback = ExcitementOccupancyFeedback
  { eofResidueTotal       :: Int
  , eofDeltaFSteps        :: Int
  , eofOccupancySurrogate :: Int
  } deriving (Eq)

{-@ reflect occupancyFromCounts @-}
occupancyFromCounts :: ClosedLoopResidueCounts -> Int -> ExcitementOccupancyFeedback
occupancyFromCounts c deltaSteps =
  let rt = countsTotal c
  in ExcitementOccupancyFeedback rt deltaSteps (rt * 1000 + deltaSteps)

data ClosedLoopRefusal
  = CRExcitementResidue Residue
  | CRSecondArgmin
  | CRF64DeltaF
  | CROpenLoopIsolation
  deriving (Eq)

data RefusalResult
  = RefusalOnly ClosedLoopRefusal
  deriving (Eq)

data ClosedLoopStepVerdict
  = CLVAccepted ExcitementOccupancyFeedback
  | CLVRefused ClosedLoopRefusal
  deriving (Eq)

data SelectResult
  = Selected Int
  | SelectResidue Residue
  deriving (Eq)

{-@ reflect refuseClosedLoopF64DeltaF @-}
refuseClosedLoopF64DeltaF :: RefusalResult
refuseClosedLoopF64DeltaF = RefusalOnly CRF64DeltaF

{-@ reflect refuseClosedLoopOpenLoopIsolation @-}
refuseClosedLoopOpenLoopIsolation :: RefusalResult
refuseClosedLoopOpenLoopIsolation = RefusalOnly CROpenLoopIsolation

{-@ data JointThermoWitness = JointThermoWitness
  { jtInternalEnergy :: Int
  , jtEntropy        :: Int
  , jtMutualInfo     :: Int
  , jtTemperature    :: Int
  } @-}
data JointThermoWitness = JointThermoWitness
  { jtInternalEnergy :: Int
  , jtEntropy        :: Int
  , jtMutualInfo     :: Int
  , jtTemperature    :: Int
  } deriving (Eq)

-- | Instance 9: Twin of @closedLoopJointThermo@.
{-@ closedLoopJointThermo :: fe:Int -> {v:JointThermoWitness | jtInternalEnergy v == fe && jtEntropy v == 0 && jtMutualInfo v == 0 && jtTemperature v == 1 && 0 < jtTemperature v} @-}
closedLoopJointThermo :: Int -> JointThermoWitness
closedLoopJointThermo fe = JointThermoWitness fe 0 0 1

{-@ inline strictImprovement @-}
strictImprovement :: Int -> Int -> Bool
strictImprovement srcFe tgtFe = tgtFe < srcFe

{-@ reflect closedLoopSelectList @-}
closedLoopSelectList :: [Int] -> SelectResult
closedLoopSelectList []    = SelectResidue RNoCandidates
closedLoopSelectList (c:_) = Selected c

-- | Theorem 8: Twin of @closedLoopEmpty@.
{-@ closedLoopEmpty :: _prior:Int -> {v:SelectResult | v == SelectResidue RNoCandidates} @-}
closedLoopEmpty :: Int -> SelectResult
closedLoopEmpty _ = closedLoopSelectList []

-- | Theorem 10: Twin of @fixtureStrictImprovementAccept@.
{-@ fixtureStrictImprovementAccept :: {v:Bool | v == True} @-}
fixtureStrictImprovementAccept :: Bool
fixtureStrictImprovementAccept = strictImprovement 10 3

-- | Theorem 11: Twin of @fixtureStrictImprovementRefuse@.
{-@ fixtureStrictImprovementRefuse :: {v:Bool | v == False} @-}
fixtureStrictImprovementRefuse :: Bool
fixtureStrictImprovementRefuse = strictImprovement 2 2

{-@ reflect isRefusedNoCandidates @-}
isRefusedNoCandidates :: ClosedLoopStepVerdict -> Bool
isRefusedNoCandidates (CLVRefused (CRExcitementResidue RNoCandidates)) = True
isRefusedNoCandidates _                                                = False

{-@ reflect isRefusalF64DeltaF @-}
isRefusalF64DeltaF :: RefusalResult -> Bool
isRefusalF64DeltaF (RefusalOnly CRF64DeltaF) = True
isRefusalF64DeltaF _                         = False

{-@ reflect isRefusalOpenLoopIsolation @-}
isRefusalOpenLoopIsolation :: RefusalResult -> Bool
isRefusalOpenLoopIsolation (RefusalOnly CROpenLoopIsolation) = True
isRefusalOpenLoopIsolation _                                 = False

-- | Theorem 12: Twin of @fixtureAcceptRecordsDelta@.
{-@ fixtureAcceptRecordsDelta :: {v:Bool | v == True} @-}
fixtureAcceptRecordsDelta :: Bool
fixtureAcceptRecordsDelta =
  let fb = occupancyFromCounts countsZero 1
  in strictImprovement 10 3 &&
     eofResidueTotal fb == 0 &&
     eofDeltaFSteps fb == 1 &&
     eofOccupancySurrogate fb == 1

-- | Theorem 13: Twin of @fixtureRefuseNoCandidates@.
{-@ fixtureRefuseNoCandidates :: {v:Bool | v == True} @-}
fixtureRefuseNoCandidates :: Bool
fixtureRefuseNoCandidates =
  let c' = incrementClosedLoopResidueCount countsZero RNoCandidates
      v  = CLVRefused (CRExcitementResidue RNoCandidates)
  in isRefusedNoCandidates v &&
     closedLoopResidueCountOf c' RNoCandidates == 1

-- | Theorem 14: Twin of @refuseF64DeltaFPositive@.
{-@ refuseF64DeltaFPositive :: {v:Bool | v == True} @-}
refuseF64DeltaFPositive :: Bool
refuseF64DeltaFPositive = isRefusalF64DeltaF refuseClosedLoopF64DeltaF

-- | Theorem 15: Twin of @refuseOpenLoopIsolationPositive@.
{-@ refuseOpenLoopIsolationPositive :: {v:Bool | v == True} @-}
refuseOpenLoopIsolationPositive :: Bool
refuseOpenLoopIsolationPositive = isRefusalOpenLoopIsolation refuseClosedLoopOpenLoopIsolation
