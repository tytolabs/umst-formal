-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}
-- |
-- LiquidHaskell twin of @Lean/Constants/SecondLawLandauerFactor.lean@ over exact rationals:
-- erasing the uniform bit at bath temperature @T > 0@ with work @T * r@ obeys the second law
-- iff @ln 2 <= r@, so @ln 2@ is the least admitted work per kelvin at every bath temperature.
module UMST.Constants.SecondLawLandauerFactor
  ( erasureWork
  , secondLawUniformBit
  , secondLawUniformBitIff
  , landauerFactorIsLeast
  ) where

import Data.Ratio (Ratio)

{-@ embed Ratio * as real @-}

{-@ inline erasureWork @-}
erasureWork :: Ratio Integer -> Ratio Integer -> Ratio Integer
erasureWork t r = t * r

{-@ inline secondLawUniformBit @-}
{-@ secondLawUniformBit :: ln2:Rational -> t:{Rational | t > 0} -> r:Rational -> Bool @-}
secondLawUniformBit :: Ratio Integer -> Ratio Integer -> Ratio Integer -> Bool
secondLawUniformBit ln2 t r = ln2 <= (t * r) / t

-- | Twin of @secondLaw_uniformBit_iff@:
--   erasing the uniform bit with work per kelvin @r@ at temperature @T > 0@ obeys
--   the second law iff @ln 2 <= r@.
{-@ secondLawUniformBitIff
      :: t:{Rational | t > 0}
      -> ln2:Rational
      -> r:Rational
      -> { secondLawUniformBit ln2 t r <=> (ln2 <= r) }
@-}
secondLawUniformBitIff :: Rational -> Rational -> Rational -> ()
secondLawUniformBitIff _ _ _ = ()

-- | Twin of @landauerFactor_isLeast@:
--   @ln 2@ is the least work per kelvin admitted by the second law for erasing one uniform bit.
{-@ landauerFactorIsLeast
      :: t:{Rational | t > 0}
      -> ln2:Rational
      -> r:Rational
      -> { secondLawUniformBit ln2 t ln2
           && (secondLawUniformBit ln2 t r => ln2 <= r) }
@-}
landauerFactorIsLeast :: Rational -> Rational -> Rational -> ()
landauerFactorIsLeast _ _ _ = ()
