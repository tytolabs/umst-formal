-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- Twin of Lean/CoordinationContract.lean, Coq/CoordinationContract.v and Agda/CoordinationContract.agda over the
-- rationals, as LiquidHaskell proofs (checked when the cabal library liquid-twins builds). As in Agda, the Landauer
-- bit energy is a parameter e with 0 <= e, which Lean instantiates with landauerBitEnergy T. The definitions are those
-- of UMST.CoordinationContract (the runtime module, whose literal divisions and list indexing the checker refuses):
-- an admitted sync pays a cost in [0, min budget desync] and leaves the budget nonnegative; drift never decreases
-- along a trace of nonnegative increments and the tick advances by the trace length; the honest credit projection
-- is unchanged by any faulty cohort.
module UMST.CoordinationContractLaws
  ( cost
  , ClockThermState (..)
  , admits
  , admitted_cost_bounded
  , admitted_budget_nonneg
  , ClockState (..)
  , clockStep
  , clockRun
  , allNonneg
  , clockRun_monotone
  , Participant (..)
  , honestCredits
  , allFaulty
  , appP
  , honestCredits_faulty_only
  , honestCredits_append_faulty
  ) where

import Data.Ratio (Ratio)
import UMST.CoreAdmissibleQ (ratQ)

{-@ embed Ratio * as real @-}

-- | The Landauer cost of a sync of `bits` bits at bit energy e.
{-@ reflect cost @-}
cost :: Rational -> Rational -> Rational
cost e bits = e * bits

data ClockThermState = ClockThermState {desyncEnergy :: Rational, budget :: Rational, totalSyncCost :: Rational}

{-@ data ClockThermState = ClockThermState {desyncEnergy :: Rational, budget :: Rational, totalSyncCost :: Rational} @-}

-- | A sync is admitted when its cost fits both the budget and the desync energy it resolves.
{-@ reflect admits @-}
admits :: Rational -> ClockThermState -> Rational -> Bool
admits e s bits = cost e bits <= budget s && cost e bits <= desyncEnergy s

{-@ admitted_cost_bounded :: e:Rational -> s:ClockThermState -> bits:Rational
      -> { 0 <= e && 0 <= bits && admits e s bits
           => 0 <= cost e bits && cost e bits <= budget s && cost e bits <= desyncEnergy s } @-}
admitted_cost_bounded :: Ratio Integer -> ClockThermState -> Ratio Integer -> ()
admitted_cost_bounded _ _ _ = ()

{-@ admitted_budget_nonneg :: e:Rational -> s:ClockThermState -> bits:Rational
      -> { 0 <= e && 0 <= bits && admits e s bits => 0 <= budget s } @-}
admitted_budget_nonneg :: Ratio Integer -> ClockThermState -> Ratio Integer -> ()
admitted_budget_nonneg e s bits = admitted_cost_bounded e s bits

data ClockState = ClockState {tick :: Int, drift :: Rational}

{-@ data ClockState = ClockState {tick :: Int, drift :: Rational} @-}

{-@ reflect clockStep @-}
clockStep :: ClockState -> Rational -> ClockState
clockStep c d = ClockState (tick c + 1) (drift c + d)

-- | The clock after a trace of increments: the left fold of clockStep.
{-@ reflect clockRun @-}
clockRun :: ClockState -> [Rational] -> ClockState
clockRun c [] = c
clockRun c (d : ds) = clockRun (clockStep c d) ds

{-@ reflect allNonneg @-}
allNonneg :: [Rational] -> Bool
allNonneg [] = True
allNonneg (d : ds) = ratQ 0 <= d && allNonneg ds

{-@ clockRun_monotone :: c:ClockState -> ds:[Rational]
      -> { allNonneg ds => drift c <= drift (clockRun c ds) && tick (clockRun c ds) == tick c + len ds } / [len ds] @-}
clockRun_monotone :: ClockState -> [Rational] -> ()
clockRun_monotone _ [] = ()
clockRun_monotone c (d : ds) = clockRun_monotone (clockStep c d) ds

data Participant = Participant {participantId :: Int, credit :: Rational, faulty :: Bool}

{-@ data Participant = Participant {participantId :: Int, credit :: Rational, faulty :: Bool} @-}

-- | The credits of the participants that are not faulty, in order.
{-@ reflect honestCredits @-}
honestCredits :: [Participant] -> [Rational]
honestCredits [] = []
honestCredits (p : ps) = if faulty p then honestCredits ps else credit p : honestCredits ps

{-@ reflect allFaulty @-}
allFaulty :: [Participant] -> Bool
allFaulty [] = True
allFaulty (p : ps) = faulty p && allFaulty ps

{-@ reflect appP @-}
appP :: [Participant] -> [Participant] -> [Participant]
appP [] fs = fs
appP (p : ps) fs = p : appP ps fs

{-@ honestCredits_faulty_only :: fs:[Participant] -> { allFaulty fs => honestCredits fs == [] } @-}
honestCredits_faulty_only :: [Participant] -> ()
honestCredits_faulty_only [] = ()
honestCredits_faulty_only (_ : fs) = honestCredits_faulty_only fs

{-@ honestCredits_append_faulty :: ps:[Participant] -> fs:[Participant]
      -> { allFaulty fs => honestCredits (appP ps fs) == honestCredits ps } @-}
honestCredits_append_faulty :: [Participant] -> [Participant] -> ()
honestCredits_append_faulty [] fs = honestCredits_faulty_only fs
honestCredits_append_faulty (_ : ps) fs = honestCredits_append_faulty ps fs
