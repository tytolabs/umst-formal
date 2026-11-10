-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- | Property tests of the sandwich stiffness identities and their passive bounds (twins of
-- Lean/Composite/Sandwich.lean, with their Coq and Agda twins), on random exact rationals.
module SandwichProps
  ( prop_face_integral
  , prop_shear_energy_equivalent
  , prop_passive_bounds
  , main
  ) where

import System.Exit (exitFailure, exitSuccess)
import Test.QuickCheck

import Composite.Sandwich

genQ :: Gen Rational
genQ = do
  d <- choose (1, 12)
  n <- choose (-24, 24)
  pure (fromIntegral (n :: Integer) / fromIntegral (d :: Integer))

genNonNeg :: Gen Rational
genNonNeg = abs <$> genQ

genPos :: Gen Rational
genPos = (\n d -> fromIntegral n / fromIntegral d) <$> choose (1 :: Integer, 24) <*> choose (1 :: Integer, 12)

-- | Twin of face_integral: two faces of thickness t centred at +-d/2 give 2E (F(b) - F(a)) = D.
prop_face_integral :: Property
prop_face_integral = forAll genQ $ \e -> forAll genQ $ \t -> forAll genQ $ \d ->
  2 * e * (antiderivSq (d / 2 + t / 2) - antiderivSq (d / 2 - t / 2)) == bendingRigidity e t d

-- | Twin of shear_energy_equivalent: the core energy at stress Q/d equals Q^2 / (2 S).
prop_shear_energy_equivalent :: Property
prop_shear_energy_equivalent = forAll genPos $ \g -> forAll genPos $ \d -> forAll genPos $ \tc -> forAll genQ $ \q ->
  (q / d) ^ (2 :: Int) * tc / (2 * g) == q ^ (2 :: Int) / (2 * shearStiffness g d tc)

-- | Twin of the passive bounds: psi(0) = 0, D and S are non-negative for E, G >= 0, and psi lies below its chords.
prop_passive_bounds :: Property
prop_passive_bounds =
  forAll genNonNeg $ \e -> forAll genNonNeg $ \g -> forAll genNonNeg $ \t -> forAll genPos $ \tc ->
  forAll genQ $ \d -> forAll genQ $ \k1 -> forAll genQ $ \g1 -> forAll genQ $ \k2 -> forAll genQ $ \g2 ->
  forAll ((/ 12) . fromIntegral <$> choose (0 :: Integer, 12)) $ \l ->
    let dd = bendingRigidity e t d
        ss = shearStiffness g d tc
    in psi dd ss 0 0 == 0 && dd >= 0 && ss >= 0
       && psi dd ss (l * k1 + (1 - l) * k2) (l * g1 + (1 - l) * g2)
            <= l * psi dd ss k1 g1 + (1 - l) * psi dd ss k2 g2

main :: IO ()
main = do
  results <- mapM (quickCheckWithResult stdArgs { maxSuccess = 500 })
    [ prop_face_integral
    , prop_shear_energy_equivalent
    , prop_passive_bounds
    ]
  if all isSuccess results then exitSuccess else exitFailure
