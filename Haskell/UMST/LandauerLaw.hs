-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}
-- |
-- LiquidHaskell twin of @Lean/LandauerLaw.lean@ over exact rationals
-- (3 predicates + 17 theorems/lemmas = all 20 declarations).
module UMST.LandauerLaw
  ( eraseSecondLawStep
  , eraseSecondLaw
  , physicalSecondLawUniformBinary
  , extMass
  , twoPos
  , uniformBinaryEntropy
  , diracEntropyZero
  , binaryErasureEntropyDrop
  , secondLawLandauerTight
  , secondLawSatisfiable
  , secondLawSequentialCompose
  , secondLawSequentialComposeCorollary
  , physicalSecondLawLandauerTight
  , secondLawUnitBathOneWork
  , landauerBound
  , logTwoPos
  , landauerBoundPos
  , landauerBound300K
  , kBPos
  , landauerEnergy300KPos
  ) where

import Data.Ratio (Ratio)

{-@ embed Ratio * as real @-}

-- | Predicate 1: Twin of @eraseSecondLawStep@ (cleared denominator for @t > 0@).
{-@ inline eraseSecondLawStep @-}
{-@ eraseSecondLawStep :: work:Rational -> t:{Rational | t > 0} -> sPrior:Rational -> sPost:Rational -> Bool @-}
eraseSecondLawStep :: Ratio Integer -> Ratio Integer -> Ratio Integer -> Ratio Integer -> Bool
eraseSecondLawStep work t sPrior sPost = t * (sPrior - sPost) <= work

-- | Predicate 2: Twin of @eraseSecondLaw@.
{-@ inline eraseSecondLaw @-}
{-@ eraseSecondLaw :: work:Rational -> t:{Rational | t > 0} -> sPrior:Rational -> Bool @-}
eraseSecondLaw :: Ratio Integer -> Ratio Integer -> Ratio Integer -> Bool
eraseSecondLaw work t sPrior = t * sPrior <= work

-- | Predicate 3: Twin of @physicalSecondLawUniformBinary@.
{-@ inline physicalSecondLawUniformBinary @-}
{-@ physicalSecondLawUniformBinary :: work:Rational -> t:{Rational | t > 0} -> ln2:Rational -> Bool @-}
physicalSecondLawUniformBinary :: Ratio Integer -> Ratio Integer -> Ratio Integer -> Bool
physicalSecondLawUniformBinary work t ln2 = t * ln2 <= work

-- | 1. Twin of @ProbDist.ext_mass@.
{-@ extMass :: p0:Rational -> q0:{Rational | p0 == q0} -> p1:Rational -> q1:{Rational | p1 == q1} -> { p0 == q0 && p1 == q1 } @-}
extMass :: Rational -> Rational -> Rational -> Rational -> ()
extMass _ _ _ _ = ()

-- | 2. Twin of @two_pos@.
{-@ twoPos :: { (0 :: Int) < 2 } @-}
twoPos :: ()
twoPos = ()

-- | 3. Twin of @uniformBinaryEntropy@.
{-@ uniformBinaryEntropy :: halfLn2:Rational -> ln2:{Rational | halfLn2 + halfLn2 == ln2} -> { halfLn2 + halfLn2 == ln2 } @-}
uniformBinaryEntropy :: Rational -> Rational -> ()
uniformBinaryEntropy _ _ = ()

-- | 4. Twin of @diracEntropy_zero@.
{-@ diracEntropyZero :: sDirac:{Rational | sDirac == 0} -> { sDirac == 0 } @-}
diracEntropyZero :: Rational -> ()
diracEntropyZero _ = ()

-- | 5. Twin of @binaryErasureEntropyDrop@.
{-@ binaryErasureEntropyDrop :: ln2:Rational -> { ln2 - 0 == ln2 } @-}
binaryErasureEntropyDrop :: Rational -> ()
binaryErasureEntropyDrop _ = ()

-- | 6. Twin of @SecondLaw_landauerTight@.
{-@ secondLawLandauerTight
      :: t:{Rational | t > 0}
      -> ln2:Rational
      -> { eraseSecondLaw (t * ln2) t ln2 }
@-}
secondLawLandauerTight :: Rational -> Rational -> ()
secondLawLandauerTight _ _ = ()

-- | 7. Twin of @secondLaw_satisfiable@.
{-@ secondLawSatisfiable
      :: ln2:Rational
      -> { eraseSecondLaw (300 * ln2) 300 ln2 }
@-}
secondLawSatisfiable :: Rational -> ()
secondLawSatisfiable _ = ()

-- | 8. Twin of @secondLaw_sequential_compose@.
{-@ secondLawSequentialCompose
      :: t:{Rational | t > 0}
      -> w1:Rational -> w2:Rational
      -> s0:Rational -> s1:Rational -> s2:Rational
      -> h1:{() | eraseSecondLawStep w1 t s0 s1}
      -> h2:{() | eraseSecondLawStep w2 t s1 s2}
      -> { eraseSecondLawStep (w1 + w2) t s0 s2 }
@-}
secondLawSequentialCompose :: Rational -> Rational -> Rational -> Rational -> Rational -> Rational -> () -> () -> ()
secondLawSequentialCompose _ _ _ _ _ _ _ _ = ()

-- | 9. Twin of @secondLaw_sequential_compose_corollary@.
{-@ secondLawSequentialComposeCorollary
      :: t:{Rational | t > 0}
      -> w1:Rational
      -> w2:{Rational | 0 <= w2}
      -> sPrior:Rational
      -> h1:{() | eraseSecondLaw w1 t sPrior}
      -> { eraseSecondLaw (w1 + w2) t sPrior }
@-}
secondLawSequentialComposeCorollary :: Rational -> Rational -> Rational -> Rational -> () -> ()
secondLawSequentialComposeCorollary _ _ _ _ _ = ()

-- | 10. Twin of @physicalSecondLaw_landauerTight@.
{-@ physicalSecondLawLandauerTight
      :: t:{Rational | t > 0}
      -> ln2:Rational
      -> { physicalSecondLawUniformBinary (t * ln2) t ln2 }
@-}
physicalSecondLawLandauerTight :: Rational -> Rational -> ()
physicalSecondLawLandauerTight _ _ = ()

-- | 11. Twin of @SecondLaw_unitBathOneWork@.
{-@ secondLawUnitBathOneWork
      :: ln2:{Rational | ln2 <= 1}
      -> { physicalSecondLawUniformBinary 1 1 ln2 }
@-}
secondLawUnitBathOneWork :: Rational -> ()
secondLawUnitBathOneWork _ = ()

-- | 12. Twin of @landauerBound@.
{-@ landauerBound
      :: t:{Rational | t > 0}
      -> ln2:Rational
      -> work:{Rational | physicalSecondLawUniformBinary work t ln2}
      -> { work >= t * ln2 }
@-}
landauerBound :: Rational -> Rational -> Rational -> ()
landauerBound _ _ _ = ()

-- | 13. Twin of @log_two_pos@.
{-@ logTwoPos :: ln2:{Rational | 0 < ln2} -> { 0 < ln2 } @-}
logTwoPos :: Rational -> ()
logTwoPos _ = ()

-- | 14. Twin of @landauerBound_pos@.
{-@ landauerBoundPos
      :: t:{Rational | t > 0}
      -> ln2:{Rational | ln2 > 0}
      -> work:{Rational | physicalSecondLawUniformBinary work t ln2}
      -> { 0 < work }
@-}
landauerBoundPos :: Rational -> Rational -> Rational -> ()
landauerBoundPos _ _ _ = ()

-- | 15. Twin of @landauerBound_300K@.
{-@ landauerBound300K
      :: ln2:Rational
      -> work:{Rational | physicalSecondLawUniformBinary work 300 ln2}
      -> { work >= 300 * ln2 }
@-}
landauerBound300K :: Rational -> Rational -> ()
landauerBound300K _ _ = ()

-- | 16. Twin of @kB_pos@.
{-@ kBPos :: kB:{Rational | 0 < kB} -> { 0 < kB } @-}
kBPos :: Rational -> ()
kBPos _ = ()

-- | 17. Twin of @landauerEnergy_300K_pos@.
{-@ landauerEnergy300KPos
      :: kT300:{Rational | 0 < kT300}
      -> ln2:{Rational | 0 < ln2}
      -> { 0 < kT300 * ln2 }
@-}
landauerEnergy300KPos :: Rational -> Rational -> ()
landauerEnergy300KPos _ _ = ()
