-- SPDX-FileCopyrightText: 2026 Santhosh Shyamsundar and Santosh Prabhu Shenbagamoorthy
-- SPDX-License-Identifier: Apache-2.0
-- |
-- Properties of "ConditionalInformation" (TOKEN-REREAD-ZERO-CONDITIONAL-INFORMATION) on random joints of X and a
-- history (Y1, Y2), with a rounding bound of 1e-9 on tables of at most 6 rows by 6 by 4 columns. The test-suite
-- conditional-information of umst-formal.cabal runs this module (-main-is ConditionalInformationProps).
module ConditionalInformationProps
  ( main
  , prop_mutualInformation_nonneg
  , prop_chain_rule
  , prop_conditional_nonneg
  , prop_readout_conditional_zero
  , prop_mutualInformation_le_entropy
  , prop_zero_info_zero_energy
  , prop_turn_product_cyclic_work_nonpos
  ) where

import System.Exit (exitFailure, exitSuccess)
import Test.QuickCheck
import ClassicalDPI (Joint, mutualInformation)
import ConditionalInformation
import PredictionFeedback (Turn (..), turnAdmissible)

roundingBound :: Double
roundingBound = 1e-9

-- | A joint of n rows by m columns from random integer weights.
genJointOf :: Int -> Int -> Gen Joint
genJointOf n m = do
  cells <- vectorOf (n * m) (choose (0, 9 :: Int))
  let cells' = if sum cells == 0 then 1 : drop 1 cells else cells
      massSum = fromIntegral (sum cells') :: Double
  pure (chunk m [fromIntegral c / massSum | c <- cells'])
  where
    chunk _ [] = []
    chunk w xs = take w xs : chunk w (drop w xs)

-- | A joint of X and a history of a first records by b second records.
genHistory :: Gen (Int, Int, Joint)
genHistory = do
  n <- choose (1, 6)
  a <- choose (1, 6)
  b <- choose (1, 4)
  j <- genJointOf n (a * b)
  pure (a, b, j)

-- | Twin of mutualInformation_nonneg.
prop_mutualInformation_nonneg :: Property
prop_mutualInformation_nonneg = forAll genHistory $ \(_, _, j) -> mutualInformation j >= negate roundingBound

-- | Twin of chain_rule.
prop_chain_rule :: Property
prop_chain_rule = forAll genHistory $ \(a, b, j) ->
  abs (mutualInformation j - (mutualInformation (earlierJoint a b j) + conditionalMutualInformation a b j)) <= roundingBound

-- | Twin of conditionalMutualInformation_nonneg.
prop_conditional_nonneg :: Property
prop_conditional_nonneg = forAll genHistory $ \(a, b, j) -> conditionalMutualInformation a b j >= negate roundingBound

-- | Twin of readout_conditional_zero: a second record that reads the first adds no information.
prop_readout_conditional_zero :: Property
prop_readout_conditional_zero = forAll (choose (1, 6)) $ \n -> forAll (choose (1, 6)) $ \a -> forAll (choose (1, 4)) $ \b ->
  forAll (genJointOf n a) $ \k -> forAll (vectorOf a (choose (0, b - 1))) $ \gTable ->
    abs (conditionalMutualInformation a b (withReadout b (gTable !!) k)) <= roundingBound

-- | Twin of mutualInformation_le_entropy.
prop_mutualInformation_le_entropy :: Property
prop_mutualInformation_le_entropy = forAll genHistory $ \(_, _, j) ->
  mutualInformation j <= entropy (map sum j) + roundingBound

genQ :: Gen Rational
genQ = do
  d <- choose (1, 12)
  n <- choose (-24, 24)
  pure (fromIntegral (n :: Integer) / fromIntegral (d :: Integer))

-- | Twin of zero_info_zero_energy.
prop_zero_info_zero_energy :: Property
prop_zero_info_zero_energy = forAll genQ $ \k -> measurementEnergy k 0 == 0

-- | Twin of turn_product_cyclic_work_nonpos: an admissible cyclic turn at zero information extracts at most 0.
prop_turn_product_cyclic_work_nonpos :: Property
prop_turn_product_cyclic_work_nonpos = forAll (abs <$> genQ) $ \k -> forAll genQ $ \w ->
  let t = Turn w 0 k 0
  in turnAdmissible t ==> turnWork t <= 0

main :: IO ()
main = do
  results <- mapM (quickCheckWithResult stdArgs { maxSuccess = 500 })
    [ prop_mutualInformation_nonneg
    , prop_chain_rule
    , prop_conditional_nonneg
    , prop_readout_conditional_zero
    , prop_mutualInformation_le_entropy
    , prop_zero_info_zero_energy
    , prop_turn_product_cyclic_work_nonpos
    ]
  if all isSuccess results then exitSuccess else exitFailure
