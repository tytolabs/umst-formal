-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | UMST.AdaptiveLoopLaws (ADAPTIVE-LOOP-LAWS):
-- LiquidHaskell refinement twin of Lean/AdaptiveLoopLaws.lean,
-- Coq/AdaptiveLoopLaws.v, and Agda/AdaptiveLoopLaws.agda.

module UMST.AdaptiveLoopLaws
  ( stepAdmissible
  , qPowAl
  , adaptiveLoopSecondLaw
  , adaptiveGainBounded
  , adaptiveContractionNSteps
  ) where

import UMST.CoreAdmissibleQ (QNum, ratQ)
import UMST.UnfoldOpenSystemCategory (OpenStep (..), stepAdmissible)

{-@ reflect qPowAl @-}
{-@ qPowAl :: x:{ QNum | 0 <= x && x <= 1 } -> n:Nat -> { v:QNum | 0 <= v && v <= 1 } / [n] @-}
qPowAl :: QNum -> Int -> QNum
qPowAl x n
  | n <= 0    = ratQ 1
  | otherwise = x * qPowAl x (n - 1)

{-@ adaptiveLoopSecondLaw
      :: st:{ OpenStep | stepAdmissible st && stepSupply st <= 0 }
      -> { v:() | stepV1 st <= stepV0 st } @-}
adaptiveLoopSecondLaw :: OpenStep -> ()
adaptiveLoopSecondLaw _ = ()

{-@ adaptiveGainBounded
      :: rho:{ QNum | 0 <= rho && rho <= 1 }
      -> e0:{ QNum | 0 <= e0 }
      -> e1:{ QNum | e1 <= rho * e0 }
      -> { v:() | e1 <= e0 } @-}
adaptiveGainBounded :: QNum -> QNum -> QNum -> ()
adaptiveGainBounded _ _ _ = ()

{-@ adaptiveContractionNSteps
      :: rho:{ QNum | 0 <= rho && rho <= 1 }
      -> e0:{ QNum | 0 <= e0 }
      -> n:Nat
      -> { v:() | 0 <= qPowAl rho n * e0 && qPowAl rho n * e0 <= e0 } @-}
adaptiveContractionNSteps :: QNum -> QNum -> Int -> ()
adaptiveContractionNSteps rho e0 n =
  let p = qPowAl rho n
  in adaptiveGainBounded p e0 (p * e0)
