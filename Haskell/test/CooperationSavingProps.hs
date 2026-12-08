-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- | QuickCheck properties for Coordination.CooperationSaving beside the LiquidHaskell proofs
-- (FORMAL-COOPERATION-SAVING-FROM-THE-ERASE-CASE; proof authority is Lean, Coq, Agda and LiquidHaskell).
module CooperationSavingProps
  ( prop_glued_floor_saving
  , prop_coordination_saving_second_law
  , prop_cooperation_amortised
  , prop_planted_single_use_free_lunch_falsified
  , main
  ) where

import System.Exit (exitFailure, exitSuccess)
import Test.QuickCheck

import Coordination.CooperationSaving

genPosQ :: Gen Rational
genPosQ = (\n d -> fromIntegral n / fromIntegral d) <$> choose (1 :: Integer, 32) <*> choose (1 :: Integer, 16)

genNonNegQ :: Gen Rational
genNonNegQ = (\n d -> fromIntegral n / fromIntegral d) <$> choose (0 :: Integer, 32) <*> choose (1 :: Integer, 16)

-- | Glued floor equals separateFloor - savingFloor and lies in [0, kBT * min(H(A), H(B))].
prop_glued_floor_saving :: Property
prop_glued_floor_saving =
  forAll genPosQ $ \kBT ->
  forAll genNonNegQ $ \hA ->
  forAll genNonNegQ $ \hB ->
  forAll genNonNegQ $ \shareFrac ->
    let cap = minQ hA hB
        info = if shareFrac <= 1 then shareFrac * cap else cap
        hAB = hA + hB - info
        s = savingFloor kBT hA hB hAB
    in gluedFloor kBT hAB == separateFloor kBT hA hB - s
         && 0 <= s
         && s <= kBT * cap

-- | SecondLaw bound on separate and glued erasures.
prop_coordination_saving_second_law :: Property
prop_coordination_saving_second_law =
  forAll genPosQ $ \kBT ->
  forAll genNonNegQ $ \hA ->
  forAll genNonNegQ $ \hB ->
  forAll genNonNegQ $ \exA ->
  forAll genNonNegQ $ \exB ->
  forAll genNonNegQ $ \exAB ->
    let hAB = max hA hB
        wA = kBT * hA + exA
        wB = kBT * hB + exB
        wAB = kBT * hAB + exAB
    in wA + wB - wAB <= exA + exB + savingFloor kBT hA hB hAB

-- | Amortisation threshold: positive iff b < n * I, and non-positive at n = 1 when I <= b.
prop_cooperation_amortised :: Property
prop_cooperation_amortised =
  forAll genPosQ $ \e ->
  forAll (fromIntegral <$> choose (1 :: Integer, 16)) $ \uses ->
  forAll genNonNegQ $ \shared ->
  forAll genNonNegQ $ \exchanged ->
    let net = netCooperationSaving e uses shared exchanged
    in net == e * (uses * shared - exchanged)
         && ((0 < net) == (exchanged < uses * shared))
         && (uses /= 1 || shared > exchanged || net <= 0)

-- | Planted fault: omitting exchange cost falsely claims a positive saving on single use with I <= b.
prop_planted_single_use_free_lunch_falsified :: Property
prop_planted_single_use_free_lunch_falsified =
  let e = 1 / 4 :: Rational
      shared = 2 :: Rational
      exchanged = 3 :: Rational
  in property (netCooperationSaving e 1 shared exchanged <= 0 && shared * e > 0)

main :: IO ()
main = do
  results <- mapM (quickCheckWithResult stdArgs { maxSuccess = 500 })
    [ prop_glued_floor_saving
    , prop_coordination_saving_second_law
    , prop_cooperation_amortised
    , prop_planted_single_use_free_lunch_falsified
    ]
  if all isSuccess results then exitSuccess else exitFailure
