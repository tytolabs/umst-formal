-- SPDX-FileCopyrightText: 2026 Santhosh Shyamsundar and Santosh Prabhu Shenbagamoorthy
-- SPDX-License-Identifier: Apache-2.0
-- |
-- Twin of Lean/UMST/GateSoundnessBounds.lean: the three bounds the gate-soundness monitor of umst-adk reads, decided
-- on random exact rationals (QuickCheck; proof authority remains Lean, Coq and Agda).
--
--   1. Every recurrence rate at or above the upper enclosure u of 1 - alpha^(1/n) is rejected at level alpha:
--      (1 - u)^n <= alpha and u <= p <= 1 give (1 - p)^n <= alpha.
--   2. Two independent labels false with probabilities at most f1 and f2 are both false with probability at most
--      f1 f2.
--   3. Ville's inequality over a finite horizon for the monitor's supermartingale: c * cross <= m, and at m = 1,
--      c alpha = 1 the crossing probability is at most alpha; the likelihood-ratio factors averaging to one at the
--      tolerance eps with g0 <= g1 satisfy the hypothesis at every p <= eps.
--
-- The test-suite gate-soundness-bounds of umst-formal.cabal runs this module (-main-is GateSoundnessBounds).
module GateSoundnessBounds
  ( main
  , cross
  , prop_zero_recurrence_bound
  , prop_concordance_bound
  , prop_ville_finite_horizon
  , prop_ville_level
  , prop_likelihood_ratio_supermartingale
  ) where

import System.Exit (exitFailure, exitSuccess)
import Test.QuickCheck

-- | A rational in [0, 1] on the grid 1/1000.
unitQ :: Gen Rational
unitQ = (\k -> fromInteger k / 1000) <$> choose (0, 1000)

-- | A rational in (0, 1) on the grid 1/1000.
openUnitQ :: Gen Rational
openUnitQ = (\k -> fromInteger k / 1000) <$> choose (1, 999)

-- | The probability that the e-process started at m reaches c within t closes.
cross :: Rational -> Rational -> Rational -> Rational -> Int -> Rational -> Rational
cross c p g0 g1 t m
  | c <= m = 1
  | t <= 0 = 0
  | otherwise = p * cross c p g0 g1 (t - 1) (m * g1) + (1 - p) * cross c p g0 g1 (t - 1) (m * g0)

-- | The monitor's factors at tolerance eps and alternative q >= eps, with a recurrence probability p <= eps.
monitorFactors :: Gen (Rational, Rational, Rational, Rational)
monitorFactors = do
  eps <- openUnitQ
  q <- (\x -> eps + (1 - eps) * x) <$> unitQ
  p <- (* eps) <$> unitQ
  pure (eps, p, (1 - q) / (1 - eps), q / eps)

-- | Law 1.
prop_zero_recurrence_bound :: Property
prop_zero_recurrence_bound =
  forAll (choose (0, 30 :: Int)) $ \n ->
    forAll unitQ $ \p ->
      forAll ((* p) <$> unitQ) $ \u ->
        let alpha = (1 - u) ^ n in (1 - p) ^ n <= alpha

-- | Law 2.
prop_concordance_bound :: Property
prop_concordance_bound =
  forAll unitQ $ \a -> forAll unitQ $ \b -> forAll unitQ $ \x -> forAll unitQ $ \y ->
    let f1 = a + (1 - a) * x
        f2 = b + (1 - b) * y
        j = a * b
    in j <= f1 * f2

-- | Law 3.
prop_ville_finite_horizon :: Property
prop_ville_finite_horizon =
  forAll monitorFactors $ \(_, p, g0, g1) ->
    forAll (choose (0, 10 :: Int)) $ \t ->
      forAll ((* 3) <$> unitQ) $ \m ->
        forAll ((* 4) <$> unitQ) $ \c ->
          p * g1 + (1 - p) * g0 <= 1 ==> c * cross c p g0 g1 t m <= m

-- | Law 3 at the monitor's level.
prop_ville_level :: Property
prop_ville_level =
  forAll monitorFactors $ \(_, p, g0, g1) ->
    forAll (choose (0, 10 :: Int)) $ \t ->
      forAll openUnitQ $ \alpha ->
        cross (1 / alpha) p g0 g1 t 1 <= alpha

-- | Law 3, its hypothesis at the monitor's factors.
prop_likelihood_ratio_supermartingale :: Property
prop_likelihood_ratio_supermartingale =
  forAll monitorFactors $ \(eps, p, g0, g1) ->
    eps * g1 + (1 - eps) * g0 == 1 && g0 <= g1 && p * g1 + (1 - p) * g0 <= 1

main :: IO ()
main = do
  results <- mapM (quickCheckWithResult stdArgs { maxSuccess = 500 })
    [ prop_zero_recurrence_bound
    , prop_concordance_bound
    , prop_ville_finite_horizon
    , prop_ville_level
    , prop_likelihood_ratio_supermartingale
    ]
  if all isSuccess results then exitSuccess else exitFailure
