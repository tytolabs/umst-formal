-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- Twin of dotList of Lean/Chem/Constants/ConstantsSheaf.lean and Lean/Chem/Environment/EnvironmentContinuum.lean
-- (Coq dot_list, Agda dotList) over the rationals, as a LiquidHaskell proof (checked when the cabal library
-- liquid-twins builds): the dot product of a list with the zero list of its length is zero.
module UMST.Chem.DotList
  ( dotList
  , zerosLike
  , dotList_zero_map
  ) where

import Data.Ratio (Ratio)
import UMST.CoreAdmissibleQ (ratQ, ratQ_zero)

{-@ embed Ratio * as real @-}

-- | The dot product of two lists, stopping at the shorter.
{-@ reflect dotList @-}
dotList :: [Rational] -> [Rational] -> Rational
dotList (x : xs) (y : ys) = x * y + dotList xs ys
dotList _ _ = ratQ 0

-- | The list of zeros of the same length (Lean List.map (fun _ => 0)).
{-@ reflect zerosLike @-}
zerosLike :: [Rational] -> [Rational]
zerosLike [] = []
zerosLike (_ : xs) = ratQ 0 : zerosLike xs

{-@ dotList_zero_map :: xs:[Rational] -> { dotList xs (zerosLike xs) == 0 } @-}
dotList_zero_map :: [Ratio Integer] -> ()
dotList_zero_map [] = ratQ_zero
dotList_zero_map (_ : xs) = ratQ_zero `seq` dotList_zero_map xs
