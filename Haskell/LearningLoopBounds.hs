-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- Twin of the bounds of Lean/LearningLoopLaws.lean, Coq/LearningLoopLaws.v and Agda/LearningLoopLaws.agda over the
-- rationals, as LiquidHaskell proofs (checked when the cabal library liquid-twins builds): a barrier step from a
-- nonnegative value stays nonnegative, a clamp lands in its interval, the scaled weights of arms within the clip lie
-- between (1 - clip) and (1 + clip) times their weights, and the apportioned total is the floors' total plus the bumps.
-- The runtime LearningLoopLaws module divides by data-dependent sums, so these laws are stated over the same
-- definitions here.
module LearningLoopBounds
  ( barrier_step_nonneg
  , clamp
  , clamp_mem
  , scaledW
  , sumW
  , sumScaled
  , armsOk
  , sumScaled_mem
  , bump
  , apportioned
  , sumApportioned
  , sumFloors
  , sumBumps
  , apportion_sum
  ) where

import Data.Ratio (Ratio)
import UMST.CoreAdmissibleQ (ratQ, ratQ_zero)

{-@ embed Ratio * as real @-}

-- | Conjunction of two proof terms: both refinements enter the context.
(&&&) :: () -> () -> ()
_ &&& _ = ()

infixl 3 &&&

-- | A barrier step (1 - g) x <= y from a nonnegative x with g <= 1 keeps y nonnegative.
{-@ barrier_step_nonneg :: g:Rational -> x:Rational -> y:Rational
      -> { g <= 1 && 0 <= x && (1 - g) * x <= y => 0 <= y } @-}
barrier_step_nonneg :: Ratio Integer -> Ratio Integer -> Ratio Integer -> ()
barrier_step_nonneg _ _ _ = ()

-- | The clamp of v into [lo, hi].
{-@ reflect clamp @-}
clamp :: Rational -> Rational -> Rational -> Rational
clamp lo hi v
  | v < lo = lo
  | hi < v = hi
  | otherwise = v

{-@ clamp_mem :: lo:Rational -> hi:Rational -> v:Rational -> { lo <= hi => lo <= clamp lo hi v && clamp lo hi v <= hi } @-}
clamp_mem :: Ratio Integer -> Ratio Integer -> Ratio Integer -> ()
clamp_mem lo hi v
  | v < lo = ()
  | hi < v = ()
  | otherwise = ()

-- | An arm (weight, move): its weight scaled by 1 + move.
{-@ reflect scaledW @-}
scaledW :: (Rational, Rational) -> Rational
scaledW (w, c) = w * (ratQ 1 + c)

{-@ reflect sumW @-}
sumW :: [(Rational, Rational)] -> Rational
sumW [] = ratQ 0
sumW ((w, _) : l) = w + sumW l

{-@ reflect sumScaled @-}
sumScaled :: [(Rational, Rational)] -> Rational
sumScaled [] = ratQ 0
sumScaled (a : l) = scaledW a + sumScaled l

-- | Every arm has a nonnegative weight and a move within [-clip, clip].
{-@ reflect armsOk @-}
armsOk :: Rational -> [(Rational, Rational)] -> Bool
armsOk _ [] = True
armsOk clip ((w, c) : l) = ratQ 0 <= w && negate clip <= c && c <= clip && armsOk clip l

{-@ sumScaled_mem :: clip:Rational -> l:[(Rational, Rational)]
      -> { armsOk clip l => (1 - clip) * sumW l <= sumScaled l && sumScaled l <= (1 + clip) * sumW l } @-}
sumScaled_mem :: Ratio Integer -> [(Rational, Rational)] -> ()
sumScaled_mem _ [] = ratQ_zero
sumScaled_mem clip ((_, _) : l) = ratQ_one &&& sumScaled_mem clip l

{-@ ratQ_one :: { ratQ 1 == 1 } @-}
ratQ_one :: ()
ratQ_one = ()

-- | The bump of a part: one when it is bumped.
{-@ reflect bump @-}
bump :: Bool -> Int
bump b = if b then 1 else 0

-- | A part (key, floor, bumped): its apportioned count, the floor plus the bump.
{-@ reflect apportioned @-}
apportioned :: (Rational, Int, Bool) -> Int
apportioned (_, f, b) = f + bump b

{-@ reflect sumApportioned @-}
sumApportioned :: [(Rational, Int, Bool)] -> Int
sumApportioned [] = 0
sumApportioned (p : l) = apportioned p + sumApportioned l

{-@ reflect sumFloors @-}
sumFloors :: [(Rational, Int, Bool)] -> Int
sumFloors [] = 0
sumFloors ((_, f, _) : l) = f + sumFloors l

{-@ reflect sumBumps @-}
sumBumps :: [(Rational, Int, Bool)] -> Int
sumBumps [] = 0
sumBumps ((_, _, b) : l) = bump b + sumBumps l

-- | The apportioned total is the floors' total plus the bumps.
{-@ apportion_sum :: l:[(Rational, Int, Bool)] -> { sumApportioned l == sumFloors l + sumBumps l } @-}
apportion_sum :: [(Rational, Int, Bool)] -> ()
apportion_sum [] = ()
apportion_sum ((_, _, _) : l) = apportion_sum l
