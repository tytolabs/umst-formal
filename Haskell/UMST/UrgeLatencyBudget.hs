-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}
-- |
-- LiquidHaskell twin of @Lean/Urge/LatencyBudget.lean@ (1 predicate + 18 theorems = 19 declarations).
module UMST.UrgeLatencyBudget
  ( LatencyBudgetTier(..)
  , LatencyBudgetCandidate(..)
  , LatencyBudgetWitness(..)
  , LatencyBudgetMorphismWitness(..)
  , LatencyBudgetMorphism(..)
  , LatencyBudgetRefusal(..)
  , LatencyBudgetVerdict(..)
  , LatencyAdmissibilityConjunct(..)
  , interactiveBudgetMs
  , localCommitBudgetMs
  , mergeRecoveryBudgetMs
  , backgroundBudgetMs
  , latencyTierBudgetMs
  , lbwTypedPredicate
  , lbwBudgetMs
  , latencyConjunctAdmits
  , latencyBudgetAdmitPred
  , evaluateWallClockSlaOperation
  , evaluateLatencyBudgetAdmit
  , witnessFromCandidate
  , applyLatencyBudgetMorphismAdmitted
  , applyLatencyBudgetMorphism
  , budgetWitnessFor
  , checkTypedBudget
  , admissibleLatencyBudget
  , latencyFixtureInteractiveCandidate
  , latencyFixtureLocalCommitCandidate
  , latencyFixtureOverBudgetCandidate
  , latencyFixtureWallClockCandidate
  , latencyFixtureConjunct
  , latencyTierInteractiveBudget
  , latencyTierLocalCommitBudget
  , latencyTierMergeRecoveryBudget
  , latencyTierBackgroundBudget
  , budgetWitnessForTyped
  , budgetWitnessForBudget
  , checkTypedBudgetOk
  , checkTypedBudgetExceeded
  , evaluateWallClockSlaRefused
  , evaluateWallClockSlaOk
  , latencyFixtureInteractiveAdmits
  , latencyFixtureLocalCommitAdmits
  , latencyFixtureOverBudgetRefused
  , latencyFixtureWallClockRefused
  , latencyFixtureApplyMorphismOk
  , latencyFixtureAdmitPredWithinTier
  , latencyFixtureAdmitPredWallClockFalse
  , latencyBudgetPositiveRefuseNotSilent
  ) where

{-@ reflect interactiveBudgetMs @-}
interactiveBudgetMs :: Int
interactiveBudgetMs = 16

{-@ reflect localCommitBudgetMs @-}
localCommitBudgetMs :: Int
localCommitBudgetMs = 100

{-@ reflect mergeRecoveryBudgetMs @-}
mergeRecoveryBudgetMs :: Int
mergeRecoveryBudgetMs = 1000

{-@ reflect backgroundBudgetMs @-}
backgroundBudgetMs :: Int
backgroundBudgetMs = 10000

data LatencyBudgetTier
  = Interactive
  | LocalCommit
  | MergeRecovery
  | Background
  deriving (Eq, Show)

{-@ reflect latencyTierBudgetMs @-}
latencyTierBudgetMs :: LatencyBudgetTier -> Int
latencyTierBudgetMs Interactive   = interactiveBudgetMs
latencyTierBudgetMs LocalCommit   = localCommitBudgetMs
latencyTierBudgetMs MergeRecovery = mergeRecoveryBudgetMs
latencyTierBudgetMs Background    = backgroundBudgetMs

data LatencyBudgetCandidate = LatencyBudgetCandidate LatencyBudgetTier Int Bool Bool
  deriving (Eq, Show)

data LatencyBudgetWitness = LatencyBudgetWitness LatencyBudgetTier Int Int Bool
  deriving (Eq, Show)

{-@ reflect lbwBudgetMs @-}
lbwBudgetMs :: LatencyBudgetWitness -> Int
lbwBudgetMs (LatencyBudgetWitness _ b _ _) = b

{-@ reflect lbwTypedPredicate @-}
lbwTypedPredicate :: LatencyBudgetWitness -> Bool
lbwTypedPredicate (LatencyBudgetWitness _ _ _ p) = p

data LatencyBudgetMorphismWitness = LatencyBudgetMorphismWitness LatencyBudgetTier Int Int Bool
  deriving (Eq, Show)

data LatencyBudgetMorphism = LatencyBudgetMorphism LatencyBudgetCandidate LatencyBudgetMorphismWitness Bool
  deriving (Eq, Show)

data LatencyBudgetRefusal
  = BudgetExceeded Int Int
  | WallClockSlaTheater
  | PhysicsGreenInvent
  | UnboundedLatencyRatioTheater
  | GateRejected Int
  deriving (Eq, Show)

data LatencyBudgetVerdict
  = AdmitOk
  | WallClockSlaRefused
  | PhysicsGreenRefused
  | RatioTheaterRefused
  | Inadmissible
  deriving (Eq, Show)

data LatencyAdmissibilityConjunct = LatencyAdmissibilityConjunct Bool Bool Bool
  deriving (Eq, Show)

{-@ reflect latencyConjunctAdmits @-}
latencyConjunctAdmits :: LatencyAdmissibilityConjunct -> Bool
latencyConjunctAdmits (LatencyAdmissibilityConjunct g t e) = g && t && e

{-@ reflect latencyBudgetAdmitPred @-}
latencyBudgetAdmitPred :: LatencyBudgetCandidate -> Bool
latencyBudgetAdmitPred (LatencyBudgetCandidate t s wc pg) =
  if wc then False
  else if pg then False
  else s <= latencyTierBudgetMs t

{-@ reflect evaluateWallClockSlaOperation @-}
evaluateWallClockSlaOperation :: Bool -> LatencyBudgetVerdict
evaluateWallClockSlaOperation wc =
  if wc then WallClockSlaRefused else AdmitOk

{-@ reflect evaluateLatencyBudgetAdmit @-}
evaluateLatencyBudgetAdmit :: LatencyBudgetCandidate -> Either LatencyBudgetRefusal LatencyBudgetWitness
evaluateLatencyBudgetAdmit (LatencyBudgetCandidate t s wc pg) =
  if pg then Left PhysicsGreenInvent
  else if wc then Left WallClockSlaTheater
  else
    let b = latencyTierBudgetMs t
    in if s <= b then Right (LatencyBudgetWitness t b s True)
       else Left (BudgetExceeded s b)

{-@ reflect witnessFromCandidate @-}
witnessFromCandidate :: LatencyBudgetCandidate -> LatencyBudgetWitness -> LatencyBudgetMorphismWitness
witnessFromCandidate _ (LatencyBudgetWitness t b s p) = LatencyBudgetMorphismWitness t b s p

{-@ reflect applyLatencyBudgetMorphismAdmitted @-}
applyLatencyBudgetMorphismAdmitted
  :: LatencyBudgetCandidate -> Bool -> LatencyBudgetWitness -> LatencyBudgetMorphism
applyLatencyBudgetMorphismAdmitted c ex w =
  LatencyBudgetMorphism c (witnessFromCandidate c w) ex

{-@ reflect applyLatencyBudgetMorphism @-}
applyLatencyBudgetMorphism
  :: LatencyBudgetCandidate -> LatencyAdmissibilityConjunct -> Bool
  -> Either LatencyBudgetRefusal LatencyBudgetMorphism
applyLatencyBudgetMorphism c@(LatencyBudgetCandidate t s _ _) conj@(LatencyAdmissibilityConjunct _ tp _) ex =
  if not (latencyConjunctAdmits conj) then
    Left (GateRejected s)
  else if not tp then
    Left WallClockSlaTheater
  else if not ex then
    Left (BudgetExceeded s (latencyTierBudgetMs t))
  else case evaluateLatencyBudgetAdmit c of
    Right w -> Right (applyLatencyBudgetMorphismAdmitted c ex w)
    Left r  -> Left r

{-@ reflect budgetWitnessFor @-}
budgetWitnessFor :: LatencyBudgetTier -> LatencyBudgetWitness
budgetWitnessFor t = LatencyBudgetWitness t (latencyTierBudgetMs t) 0 True

{-@ reflect checkTypedBudget @-}
checkTypedBudget :: LatencyBudgetTier -> Int -> Either LatencyBudgetRefusal LatencyBudgetWitness
checkTypedBudget t s = evaluateLatencyBudgetAdmit (LatencyBudgetCandidate t s False False)

-- | Predicate: Twin of @admissibleLatencyBudget@.
{-@ inline admissibleLatencyBudget @-}
admissibleLatencyBudget :: Bool -> Bool -> Bool -> Bool
admissibleLatencyBudget gateChecked typedPred excitementOk =
  gateChecked && typedPred && excitementOk

{-@ reflect latencyFixtureInteractiveCandidate @-}
latencyFixtureInteractiveCandidate :: LatencyBudgetCandidate
latencyFixtureInteractiveCandidate = LatencyBudgetCandidate Interactive 10 False False

{-@ reflect latencyFixtureLocalCommitCandidate @-}
latencyFixtureLocalCommitCandidate :: LatencyBudgetCandidate
latencyFixtureLocalCommitCandidate = LatencyBudgetCandidate LocalCommit 80 False False

{-@ reflect latencyFixtureOverBudgetCandidate @-}
latencyFixtureOverBudgetCandidate :: LatencyBudgetCandidate
latencyFixtureOverBudgetCandidate = LatencyBudgetCandidate LocalCommit (localCommitBudgetMs + 1) False False

{-@ reflect latencyFixtureWallClockCandidate @-}
latencyFixtureWallClockCandidate :: LatencyBudgetCandidate
latencyFixtureWallClockCandidate = LatencyBudgetCandidate LocalCommit 50 True False

{-@ reflect latencyFixtureConjunct @-}
latencyFixtureConjunct :: LatencyAdmissibilityConjunct
latencyFixtureConjunct = LatencyAdmissibilityConjunct True True True

-- 1..4: tier budgets
{-@ latencyTierInteractiveBudget :: { latencyTierBudgetMs Interactive == interactiveBudgetMs } @-}
latencyTierInteractiveBudget :: ()
latencyTierInteractiveBudget = ()

{-@ latencyTierLocalCommitBudget :: { latencyTierBudgetMs LocalCommit == localCommitBudgetMs } @-}
latencyTierLocalCommitBudget :: ()
latencyTierLocalCommitBudget = ()

{-@ latencyTierMergeRecoveryBudget :: { latencyTierBudgetMs MergeRecovery == mergeRecoveryBudgetMs } @-}
latencyTierMergeRecoveryBudget :: ()
latencyTierMergeRecoveryBudget = ()

{-@ latencyTierBackgroundBudget :: { latencyTierBudgetMs Background == backgroundBudgetMs } @-}
latencyTierBackgroundBudget :: ()
latencyTierBackgroundBudget = ()

-- 5..6: budgetWitnessFor
{-@ budgetWitnessForTyped :: t:LatencyBudgetTier -> { lbwTypedPredicate (budgetWitnessFor t) == True } @-}
budgetWitnessForTyped :: LatencyBudgetTier -> ()
budgetWitnessForTyped _ = ()

{-@ budgetWitnessForBudget :: t:LatencyBudgetTier -> { lbwBudgetMs (budgetWitnessFor t) == latencyTierBudgetMs t } @-}
budgetWitnessForBudget :: LatencyBudgetTier -> ()
budgetWitnessForBudget _ = ()

-- 7..8: checkTypedBudget ok & exceeded
{-@ checkTypedBudgetOk
      :: t:LatencyBudgetTier
      -> s:{Int | s <= latencyTierBudgetMs t}
      -> { checkTypedBudget t s == Right (LatencyBudgetWitness t (latencyTierBudgetMs t) s True) }
@-}
checkTypedBudgetOk :: LatencyBudgetTier -> Int -> ()
checkTypedBudgetOk _ _ = ()

{-@ checkTypedBudgetExceeded
      :: t:LatencyBudgetTier
      -> s:{Int | latencyTierBudgetMs t < s}
      -> { checkTypedBudget t s == Left (BudgetExceeded s (latencyTierBudgetMs t)) }
@-}
checkTypedBudgetExceeded :: LatencyBudgetTier -> Int -> ()
checkTypedBudgetExceeded _ _ = ()

-- 9..10: wall-clock SLA verdict
{-@ evaluateWallClockSlaRefused :: { evaluateWallClockSlaOperation True == WallClockSlaRefused } @-}
evaluateWallClockSlaRefused :: ()
evaluateWallClockSlaRefused = ()

{-@ evaluateWallClockSlaOk :: { evaluateWallClockSlaOperation False == AdmitOk } @-}
evaluateWallClockSlaOk :: ()
evaluateWallClockSlaOk = ()

-- 11..18: fixtures & positive refusal
{-@ latencyFixtureInteractiveAdmits
      :: { evaluateLatencyBudgetAdmit latencyFixtureInteractiveCandidate
           == Right (LatencyBudgetWitness Interactive interactiveBudgetMs 10 True) }
@-}
latencyFixtureInteractiveAdmits :: ()
latencyFixtureInteractiveAdmits = ()

{-@ latencyFixtureLocalCommitAdmits
      :: { evaluateLatencyBudgetAdmit latencyFixtureLocalCommitCandidate
           == Right (LatencyBudgetWitness LocalCommit localCommitBudgetMs 80 True) }
@-}
latencyFixtureLocalCommitAdmits :: ()
latencyFixtureLocalCommitAdmits = ()

{-@ latencyFixtureOverBudgetRefused
      :: { evaluateLatencyBudgetAdmit latencyFixtureOverBudgetCandidate
           == Left (BudgetExceeded (localCommitBudgetMs + 1) localCommitBudgetMs) }
@-}
latencyFixtureOverBudgetRefused :: ()
latencyFixtureOverBudgetRefused = ()

{-@ latencyFixtureWallClockRefused
      :: { evaluateLatencyBudgetAdmit latencyFixtureWallClockCandidate
           == Left WallClockSlaTheater }
@-}
latencyFixtureWallClockRefused :: ()
latencyFixtureWallClockRefused = ()

{-@ latencyFixtureApplyMorphismOk
      :: { applyLatencyBudgetMorphism latencyFixtureLocalCommitCandidate latencyFixtureConjunct True
           == Right (applyLatencyBudgetMorphismAdmitted latencyFixtureLocalCommitCandidate True
                       (LatencyBudgetWitness LocalCommit localCommitBudgetMs 80 True)) }
@-}
latencyFixtureApplyMorphismOk :: ()
latencyFixtureApplyMorphismOk = ()

{-@ latencyFixtureAdmitPredWithinTier
      :: { latencyBudgetAdmitPred latencyFixtureLocalCommitCandidate == True }
@-}
latencyFixtureAdmitPredWithinTier :: ()
latencyFixtureAdmitPredWithinTier = ()

{-@ latencyFixtureAdmitPredWallClockFalse
      :: { latencyBudgetAdmitPred latencyFixtureWallClockCandidate == False }
@-}
latencyFixtureAdmitPredWallClockFalse :: ()
latencyFixtureAdmitPredWallClockFalse = ()

{-@ latencyBudgetPositiveRefuseNotSilent
      :: { evaluateWallClockSlaOperation True /= AdmitOk }
@-}
latencyBudgetPositiveRefuseNotSilent :: ()
latencyBudgetPositiveRefuseNotSilent = ()
