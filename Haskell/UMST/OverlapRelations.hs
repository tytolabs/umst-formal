-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--ple-with-undecided-guards" @-}

-- | OverlapRelations (FORMAL-OVERLAP-RELATIONS):
-- LiquidHaskell refinement twin of Lean/OverlapRelations.lean,
-- Coq/OverlapRelations.v, and Agda/OverlapRelations.agda.

module UMST.OverlapRelations
  ( duplicate
  , duplicateEquivalence
  , composes
  , composesPreorder
  , functionalOverlap
  , cexScore
  , cexOverlap
  , functionalOverlapSymmetric
  ) where

import UMST.CoreAdmissibleQ (QNum)

{-@ reflect duplicate @-}
duplicate :: Int -> Int -> Bool
duplicate a b = a == b

{-@ duplicateEquivalence
      :: a:Int -> b:Int -> c:Int
      -> { v:() | duplicate a a
               && (duplicate a b => duplicate b a)
               && ((duplicate a b && duplicate b c) => duplicate a c) } @-}
duplicateEquivalence :: Int -> Int -> Int -> ()
duplicateEquivalence _ _ _ = ()

{-@ reflect composes @-}
composes :: Int -> Int -> Bool
composes a b = a <= b

{-@ composesPreorder
      :: a:Int -> b:Int -> c:Int
      -> { v:() | composes a a
               && ((composes a b && composes b c) => composes a c) } @-}
composesPreorder :: Int -> Int -> Int -> ()
composesPreorder _ _ _ = ()

{-@ reflect functionalOverlap @-}
functionalOverlap :: QNum -> QNum -> Bool
functionalOverlap tau s = tau <= s

{-@ reflect cexScore @-}
cexScore :: Int -> Int -> Int
cexScore x y
  | x == 0 && y == 2 = 0
  | x == 2 && y == 0 = 0
  | otherwise        = 1

{-@ reflect cexOverlap @-}
cexOverlap :: Int -> Int -> Bool
cexOverlap tau s = tau <= s

{-@ functionalOverlapSymmetric
      :: tau:QNum
      -> sAB:QNum
      -> sBA:{ QNum | sBA == sAB }
      -> { v:() | (functionalOverlap tau sAB => functionalOverlap tau sBA)
               && cexScore 0 1 == cexScore 1 0
               && cexScore 1 2 == cexScore 2 1
               && cexScore 0 2 == cexScore 2 0
               && cexOverlap 1 (cexScore 0 1)
               && cexOverlap 1 (cexScore 1 2)
               && not (cexOverlap 1 (cexScore 0 2)) } @-}
functionalOverlapSymmetric :: QNum -> QNum -> QNum -> ()
functionalOverlapSymmetric _ _ _ = ()
