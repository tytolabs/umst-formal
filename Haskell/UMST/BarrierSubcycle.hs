-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | UMST.BarrierSubcycle (FORMAL-BARRIER-SUBCYCLE):
-- LiquidHaskell refinement twin of Lean/BarrierSubcycle.lean,
-- Coq/BarrierSubcycle.v, and Agda/BarrierSubcycle.agda.

module UMST.BarrierSubcycle
  ( minBarrier
  , bernoulliIneqQ
  , bernoulliSubcycleFloor
  , bernoulliHalfStepRefusal
  , minBarrierNonnegIff
  ) where

import UMST.CoreAdmissibleQ (QNum)

{-@ reflect minBarrier @-}
minBarrier :: QNum -> QNum -> QNum
minBarrier b1 b2 = if b1 <= b2 then b1 else b2

{-@ bernoulliIneqQ
      :: x:{ QNum | -1 <= x } -> nQ:{ QNum | 0 <= nQ } -> powVal:QNum
      -> { _ : () | 1 + nQ * x <= powVal }
      -> { v:() | 1 + nQ * x <= powVal } @-}
bernoulliIneqQ :: QNum -> QNum -> QNum -> () -> ()
bernoulliIneqQ _ _ _ _ = ()

{-@ bernoulliSubcycleFloor
      :: g:QNum -> nQ:{ QNum | 0 < nQ && g <= nQ } -> powVal:QNum
      -> { _ : () | 1 + nQ * (0 - g / nQ) <= powVal }
      -> { v:() | 1 - g <= powVal } @-}
bernoulliSubcycleFloor :: QNum -> QNum -> QNum -> () -> ()
bernoulliSubcycleFloor _ _ _ _ = ()

{-@ bernoulliHalfStepRefusal
      :: g:QNum -> sq:{ QNum | sq == (g / 2) * (g / 2) && 0 <= sq }
      -> { v:() | not ((1 - g / 2) * (1 - g / 2) < 1 - g) } @-}
bernoulliHalfStepRefusal :: QNum -> QNum -> ()
bernoulliHalfStepRefusal _ _ = ()

{-@ minBarrierNonnegIff
      :: b1:QNum -> b2:QNum
      -> { v:() | (0 <= minBarrier b1 b2) <=> (0 <= b1 && 0 <= b2) } @-}
minBarrierNonnegIff :: QNum -> QNum -> ()
minBarrierNonnegIff b1 b2 = if b1 <= b2 then () else ()
