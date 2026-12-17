-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | UMST.Fatigue (FORMAL-FATIGUE):
-- LiquidHaskell refinement twin of Lean/Fatigue.lean, Coq/Fatigue.v,
-- and Agda/Fatigue.agda (Palmgren-Miner accumulation & Paris crack growth).

module UMST.Fatigue
  ( MinerVerdict (..)
  , minerStep
  , minerVerdict
  , qPowFat
  , parisStep
  , minerAccumulationMonotone
  , minerRuptureRefused
  , parisGrowthMonotone
  ) where

import UMST.CoreAdmissibleQ (QNum, ratQ)

{-@ data MinerVerdict = Intact | Ruptured @-}
data MinerVerdict = Intact | Ruptured deriving (Eq)

{-@ reflect minerStep @-}
{-@ minerStep :: QNum -> QNum -> { nLife:QNum | nLife > 0 } -> QNum @-}
minerStep :: QNum -> QNum -> QNum -> QNum
minerStep d n nLife = d + n / nLife

{-@ reflect minerVerdict @-}
minerVerdict :: QNum -> MinerVerdict
minerVerdict d
  | d < ratQ 1 = Intact
  | otherwise  = Ruptured

{-@ reflect qPowFat @-}
{-@ qPowFat :: x:{ QNum | 0 <= x } -> m:Nat -> { v:QNum | 0 <= v } / [m] @-}
qPowFat :: QNum -> Int -> QNum
qPowFat x m
  | m <= 0    = ratQ 1
  | otherwise = x * qPowFat x (m - 1)

{-@ reflect parisStep @-}
{-@ parisStep :: QNum -> QNum -> QNum -> { dk:QNum | 0 <= dk } -> Nat -> QNum @-}
parisStep :: QNum -> QNum -> QNum -> QNum -> Int -> QNum
parisStep a dN c deltaK m = a + dN * c * qPowFat deltaK m

{-@ minerAccumulationMonotone
      :: d:QNum -> n:{ QNum | 0 <= n } -> nLife:{ QNum | 0 < nLife }
      -> { v:() | d <= minerStep d n nLife && 0 <= n / nLife } @-}
minerAccumulationMonotone :: QNum -> QNum -> QNum -> ()
minerAccumulationMonotone _ _ _ = ()

{-@ minerRuptureRefused
      :: d:{ QNum | ratQ 1 <= d }
      -> { v:() | minerVerdict d == Ruptured } @-}
minerRuptureRefused :: QNum -> ()
minerRuptureRefused _ = ()

{-@ parisGrowthMonotone
      :: a:QNum -> dN:{ QNum | 0 <= dN } -> c:{ QNum | 0 <= c }
      -> deltaK:{ QNum | 0 <= deltaK } -> m:Nat
      -> { v:() | a <= parisStep a dN c deltaK m && 0 <= dN * c * qPowFat deltaK m } @-}
parisGrowthMonotone :: QNum -> QNum -> QNum -> QNum -> Int -> ()
parisGrowthMonotone _ dN c deltaK m =
  let p = qPowFat deltaK m
  in if dN * c >= 0 && p >= 0 then () else ()
