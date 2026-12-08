-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- | QuickCheck properties for UnfoldLaxDiscretisation beside the LiquidHaskell proofs
-- (UNFOLD-LAX-DISCRETISATION; proof authority is Lean, Coq, Agda and LiquidHaskell).
module UnfoldLaxDiscretisationProps
  ( prop_lax_compose_assoc
  , prop_lax_grade_honest_compose
  , prop_refinement_commutes
  , prop_event_ledger_order_free
  , prop_planted_unrecorded_defect_drift_falsified
  , main
  ) where

import System.Exit (exitFailure, exitSuccess)
import Test.QuickCheck

import UnfoldLaxDiscretisation

genNonNegQ :: Gen Rational
genNonNegQ = (\n d -> fromIntegral n / fromIntegral d) <$> choose (0 :: Integer, 32) <*> choose (1 :: Integer, 16)

genQ :: Gen Rational
genQ = (\n d -> fromIntegral n / fromIntegral d) <$> choose (-32 :: Integer, 32) <*> choose (1 :: Integer, 16)

genHonestGrade :: Gen DiscretisationGrade
genHonestGrade = do
  e <- genNonNegQ
  fl <- genNonNegQ
  ex <- genNonNegQ
  info <- genNonNegQ
  pure (DiscretisationGrade e fl (fl + ex) info)

prop_lax_compose_assoc :: Property
prop_lax_compose_assoc =
  forAll genHonestGrade $ \g1 ->
  forAll genHonestGrade $ \g2 ->
  forAll genHonestGrade $ \g3 ->
  forAll genNonNegQ $ \d1 ->
  forAll genNonNegQ $ \d2 ->
    composeGrade (composeGrade g1 g2 d1) g3 d2 == composeGrade g1 (composeGrade g2 g3 d2) d1

prop_lax_grade_honest_compose :: Property
prop_lax_grade_honest_compose =
  forAll genHonestGrade $ \g1 ->
  forAll genHonestGrade $ \g2 ->
  forAll genNonNegQ $ \d ->
    honestGrade (composeGrade g1 g2 d)

prop_refinement_commutes :: Property
prop_refinement_commutes =
  forAll genQ $ \yTrue ->
  forAll genQ $ \yH ->
  forAll genQ $ \yHalf ->
    let epsH = absQ (yH - yTrue)
        epsHalf = absQ (yHalf - yTrue)
    in absQ (yH - yHalf) <= epsH + epsHalf

prop_event_ledger_order_free :: Property
prop_event_ledger_order_free =
  forAll genHonestGrade $ \g1 ->
  forAll genHonestGrade $ \g2 ->
    addGrade g1 g2 == addGrade g2 g1

-- | Planted fault: hiding a positive lax defect violates the composite error bound.
prop_planted_unrecorded_defect_drift_falsified :: Property
prop_planted_unrecorded_defect_drift_falsified =
  let g1 = DiscretisationGrade (1 / 4) (1 / 8) (1 / 4) 1
      g2 = DiscretisationGrade (1 / 4) (1 / 8) (1 / 4) 1
      defect = 1 / 2 :: Rational
      composed = composeGrade g1 g2 defect
      hidden = composeGrade g1 g2 0
  in property (approxErr composed > approxErr hidden && approxErr composed == 1)

main :: IO ()
main = do
  results <- mapM (quickCheckWithResult stdArgs { maxSuccess = 500 })
    [ prop_lax_compose_assoc
    , prop_lax_grade_honest_compose
    , prop_refinement_commutes
    , prop_event_ledger_order_free
    , prop_planted_unrecorded_defect_drift_falsified
    ]
  if all isSuccess results then exitSuccess else exitFailure
