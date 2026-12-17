-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- | UMST.SeparationCost (FORMAL-SEPARATION-COST-MIXING-ENTROPY).
module UMST.SeparationCost
  ( mixingEntropyTermNonneg
  , separationWorkFloor
  , underfundedSeparationRefused
  ) where

import UMST.CoreAdmissibleQ (QNum)

{-@ mixingEntropyTermNonneg
      :: x:{ QNum | 0 <= x } -> logInvX:{ QNum | 0 <= logInvX }
      -> { v:() | 0 <= x * logInvX } @-}
mixingEntropyTermNonneg :: QNum -> QNum -> ()
mixingEntropyTermNonneg _ _ = ()

{-@ separationWorkFloor
      :: temp:{ QNum | 0 <= temp } -> nR:{ QNum | 0 <= nR } -> dSmix:{ QNum | 0 <= dSmix }
      -> wIn:{ QNum | temp * (nR * dSmix) <= wIn }
      -> { v:() | 0 <= temp * (nR * dSmix) && 0 <= wIn } @-}
separationWorkFloor :: QNum -> QNum -> QNum -> QNum -> ()
separationWorkFloor _ nR dSmix _ = if nR * dSmix >= 0 then () else ()

{-@ underfundedSeparationRefused
      :: temp:QNum -> dSmix:QNum -> wIn:{ QNum | wIn < temp * dSmix }
      -> { v:() | not (temp * dSmix <= wIn) } @-}
underfundedSeparationRefused :: QNum -> QNum -> QNum -> ()
underfundedSeparationRefused _ _ _ = ()
