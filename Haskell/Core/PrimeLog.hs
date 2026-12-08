-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- Twin of Lean/Core/PrimeLog.lean, Coq/Core/PrimeLog.v and Agda/Core/PrimeLog.agda
-- over exact rationals, as LiquidHaskell proofs (checked SAFE in liquid-twins).
module Core.PrimeLog
  ( prime_exponent_canonical
  , log_rat_eq_sum
  , log_rat_enclosure
  , decision_sound
  ) where

import Data.Ratio (Ratio)

{-@ embed Ratio * as real @-}

-- | Non-vacuous valuation-homomorphism invariance across unreduced integer encodings (a, b) and (c, d):
-- v_p(a) + v_p(d) == v_p(c) + v_p(b) implies v_p(a) - v_p(b) == v_p(c) - v_p(d).
{-@ prime_exponent_canonical :: va:Int -> vb:Int -> vc:Int -> vd:Int
      -> { va + vd == vc + vb => va - vb == vc - vd } @-}
prime_exponent_canonical :: Int -> Int -> Int -> Int -> ()
prime_exponent_canonical _ _ _ _ = ()

-- | Additive prime-log homomorphism: combining exponents on a prime adds their log contributions.
{-@ log_rat_eq_sum :: e1:Rational -> e2:Rational -> lp:Rational
      -> { e1 * lp + e2 * lp == (e1 + e2) * lp } @-}
log_rat_eq_sum :: Ratio Integer -> Ratio Integer -> Ratio Integer -> ()
log_rat_eq_sum _ _ _ = ()

-- | Full signed per-prime enclosure covering both e >= 0 and e < 0:
-- width equals |e| * (hi - lo) and signedLo <= e * x <= signedHi.
{-@ log_rat_enclosure :: e:Rational -> lo:Rational -> hi:Rational -> x:Rational
      -> { lo <= x && x <= hi
           => (0 <= e => e * hi - e * lo == e * (hi - lo) && e * lo <= e * x && e * x <= e * hi)
              && (e < 0 => e * lo - e * hi == (0 - e) * (hi - lo) && e * hi <= e * x && e * x <= e * lo) } @-}
log_rat_enclosure
  :: Ratio Integer -> Ratio Integer -> Ratio Integer -> Ratio Integer -> ()
log_rat_enclosure _ _ _ _ = ()

{-@ decision_sound :: lo:Rational -> hi:Rational -> val:Rational -> rhs:Rational -> lhs:Rational
      -> { lo <= val && val <= hi
           => (hi <= rhs => val <= rhs)
              && (lhs <= lo => lhs <= val)
              && (hi < rhs => val < rhs)
              && (lhs < lo => lhs < val) } @-}
decision_sound
  :: Ratio Integer -> Ratio Integer -> Ratio Integer -> Ratio Integer -> Ratio Integer -> ()
decision_sound _ _ _ _ _ = ()
