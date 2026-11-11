-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- The laws nested-solve composition relies on, on exact rationals; twin of Lean/UnfoldKleisli.lean,
-- Coq/UnfoldKleisli.v and Agda/UnfoldKleisli.agda. A nested solve is refused or done with a value and a spend (measured
-- energy, Landauer floor); bind threads refusals and adds spends. test/UnfoldKleisliProps.hs decides the statements on
-- random solves and Kleisli arrows.
module UnfoldKleisli
  ( Spend (..)
  , szero
  , sadd
  , honest
  , Thermo
  , unit
  , bind
  , kcomp
  , Interval (..)
  , mem
  , iadd
  , symI
  , honest_zero
  , honest_add
  , ssum
  , allHonest
  , honest_sum
  , mem_add
  , sumFst
  , sumSnd
  , allInSym
  , mem_sum_sym
  ) where

import Data.Ratio (Ratio)
import UMST.CoreAdmissibleQ (ratQ, ratQ_zero)

{-@ embed Ratio * as real @-}

-- | The spend a solve posts: the measured energy and the Landauer floor of the bits it erased.
data Spend = Spend { measured :: Rational, floorJ :: Rational }
  deriving (Eq, Show)

{-@ data Spend = Spend { measured :: Rational, floorJ :: Rational } @-}

-- | The empty spend.
{-@ reflect szero @-}
szero :: Spend
szero = Spend (ratQ 0) (ratQ 0)

-- | Spends add componentwise.
{-@ reflect sadd @-}
sadd :: Spend -> Spend -> Spend
sadd (Spend a b) (Spend c d) = Spend (a + c) (b + d)

-- | A spend is honest when its measured energy is at least its floor.
{-@ reflect honest @-}
honest :: Spend -> Bool
honest s = floorJ s <= measured s

-- | A nested solve: a refusal, or a value with the spend that produced it.
type Thermo e a = Either e (a, Spend)

-- | The monad unit: a value at no spend.
unit :: a -> Thermo e a
unit a = Right (a, szero)

-- | Kleisli bind: a refusal stops the chain, spends add.
bind :: Thermo e a -> (a -> Thermo e b) -> Thermo e b
bind (Left e) _ = Left e
bind (Right (a, s)) f = case f a of
  Left e -> Left e
  Right (b, t) -> Right (b, sadd s t)

-- | Kleisli composition of nested solves.
kcomp :: (a -> Thermo e b) -> (b -> Thermo e c) -> a -> Thermo e c
kcomp f g a = bind (f a) g

-- | A closed rational interval.
data Interval = Interval { lo :: Rational, hi :: Rational }
  deriving (Eq, Show)

{-@ data Interval = Interval { lo :: Rational, hi :: Rational } @-}

-- | Membership in an interval.
{-@ reflect mem @-}
mem :: Interval -> Rational -> Bool
mem i x = lo i <= x && x <= hi i

-- | Interval addition.
{-@ reflect iadd @-}
iadd :: Interval -> Interval -> Interval
iadd i j = Interval (lo i + lo j) (hi i + hi j)

-- | The symmetric tolerance interval [-tau, tau].
{-@ reflect symI @-}
symI :: Rational -> Interval
symI t = Interval (negate t) t

-- * The laws as LiquidHaskell proofs (twins of Lean UnfoldKleisli over the rationals)

-- | Conjunction of two proof terms: both refinements enter the context.
(&&&) :: () -> () -> ()
_ &&& _ = ()

infixl 3 &&&

-- | L1: the zero spend is honest.
{-@ honest_zero :: { honest szero } @-}
honest_zero :: ()
honest_zero = ratQ_zero

-- | L2: honesty is closed under addition.
{-@ honest_add :: s:Spend -> t:Spend -> { honest s && honest t => honest (sadd s t) } @-}
honest_add :: Spend -> Spend -> ()
honest_add (Spend _ _) (Spend _ _) = ()

-- | The sum of a list of spends, the right fold of sadd from szero.
{-@ reflect ssum @-}
ssum :: [Spend] -> Spend
ssum [] = szero
ssum (s : l) = sadd s (ssum l)

{-@ reflect allHonest @-}
allHonest :: [Spend] -> Bool
allHonest [] = True
allHonest (s : l) = honest s && allHonest l

-- | L2 over a list: a sum of honest spends is honest.
{-@ honest_sum :: l:[Spend] -> { allHonest l => honest (ssum l) } @-}
honest_sum :: [Spend] -> ()
honest_sum [] = honest_zero
honest_sum (s : l) = honest_sum l &&& honest_add s (ssum l)

-- | Interval membership adds: x in I and y in J give x + y in I + J.
{-@ mem_add :: i:Interval -> j:Interval -> x:Rational -> y:Rational
      -> { mem i x && mem j y => mem (iadd i j) (x + y) } @-}
mem_add :: Interval -> Interval -> Ratio Integer -> Ratio Integer -> ()
mem_add (Interval _ _) (Interval _ _) _ _ = ()

{-@ reflect sumFst @-}
sumFst :: [(Rational, Rational)] -> Rational
sumFst [] = ratQ 0
sumFst ((x, _) : l) = x + sumFst l

{-@ reflect sumSnd @-}
sumSnd :: [(Rational, Rational)] -> Rational
sumSnd [] = ratQ 0
sumSnd ((_, t) : l) = t + sumSnd l

{-@ reflect allInSym @-}
allInSym :: [(Rational, Rational)] -> Bool
allInSym [] = True
allInSym ((x, t) : l) = mem (symI t) x && allInSym l

-- | A sum of values each within its symmetric bound lies within the symmetric bound of the summed bounds.
{-@ mem_sum_sym :: l:[(Rational, Rational)] -> { allInSym l => mem (symI (sumSnd l)) (sumFst l) } @-}
mem_sum_sym :: [(Rational, Rational)] -> ()
mem_sum_sym [] = ratQ_zero
mem_sum_sym (_ : l) = mem_sum_sym l
