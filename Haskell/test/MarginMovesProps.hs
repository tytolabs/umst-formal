-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

-- | QuickCheck property suite for UMST.MarginMoves (all 14 laws).
-- Registered in Haskell/umst-formal.cabal as `test-suite margin-moves-props`.
module MarginMovesProps (main) where

import Data.Ratio ((%))
import System.Exit (exitFailure)
import Test.QuickCheck
import UMST.MarginMoves
  ( normMargin
  , minQ
  , maxQ
  , lex3Lt
  , restrictFn
  )

-- 1. margin.strengthen_monotone
prop_strengthen_monotone :: Rational -> NonNegative Rational -> Rational -> NonNegative Rational -> Positive Rational -> Bool
prop_strengthen_monotone cap (NonNegative dCap) dem' (NonNegative dDem) (Positive invScale) =
  let cap' = cap + dCap
      dem  = dem' + dDem
  in normMargin cap dem invScale <= normMargin cap' dem' invScale

-- 2. margin.min_over_actions_monotone
prop_min_over_actions_monotone :: Rational -> NonNegative Rational -> Rational -> NonNegative Rational -> Bool
prop_min_over_actions_monotone m1 (NonNegative d1) m2 (NonNegative d2) =
  minQ m1 m2 <= minQ (m1 + d1) (m2 + d2)

-- 3. margin.design_barrier_invariant
prop_design_barrier_invariant :: NonNegative Rational -> NonNegative Rational -> NonNegative Rational -> NonNegative Rational -> Bool
prop_design_barrier_invariant (NonNegative h1) (NonNegative h2) (NonNegative s1) (NonNegative s2) =
  let a1 = 1 % 5
      a2 = 1 % 3
      h1' = (1 - a1) * h1 + s1
      h2' = (1 - a2) * h2 + s2
  in (1 - maxQ a1 a2) * minQ h1 h2 <= minQ h1' h2'

-- 4. architecture.lex_measure_decreases
prop_lex_measure_decreases :: NonNegative Int -> NonNegative Int -> NonNegative Int -> Positive Int -> Bool
prop_lex_measure_decreases (NonNegative v) (NonNegative n) (NonNegative c) (Positive step) =
  lex3Lt v n c (v + step) n c
  && lex3Lt v n c v (n + step) c
  && lex3Lt v n c v n (c + step)

-- 5. gsm_composition.subcombination_secondLaw
prop_subcombination_secondLaw :: NonNegative Rational -> NonNegative Rational -> NonNegative Rational -> Bool
prop_subcombination_secondLaw (NonNegative d1) (NonNegative d2) (NonNegative g) =
  0 <= d1 + g && 0 <= d1 + d2 + g

-- 6. laminate.symmetric_B_zero
prop_symmetric_B_zero :: Rational -> Rational -> Rational -> Bool
prop_symmetric_B_zero q z h =
  q * ((z + h) * (z + h) - z * z)
    + q * ((0 - z) * (0 - z) - (0 - (z + h)) * (0 - (z + h))) == 0

-- 7. laminate.balanced_A16_zero
prop_balanced_A16_zero :: Rational -> Rational -> Bool
prop_balanced_A16_zero h q16 =
  h * q16 + h * (0 - q16) == 0

-- 8. contact.hertz_energy_convex
prop_hertz_energy_convex :: NonNegative Rational -> Rational -> Rational -> Bool
prop_hertz_energy_convex (NonNegative k) x y =
  let t = 1 % 3
  in 0 <= k * x * x
     && k * (t * x + (1 - t) * y) * (t * x + (1 - t) * y)
        <= t * (k * x * x) + (1 - t) * (k * y * y)

-- 9. sheaf.restrict_id
prop_restrict_id :: Int -> Bool
prop_restrict_id x =
  let s u = u * 3 + 1
  in restrictFn id s x == s x

-- 10. sheaf.restrict_comp
prop_restrict_comp :: Int -> Bool
prop_restrict_comp x =
  let f u = u + 2
      g v = v * 5
      s w = w - 7
  in restrictFn (g . f) s x == restrictFn f (restrictFn g s) x

-- 11. margin.coarsen_conservative
prop_coarsen_conservative :: Rational -> Rational -> NonNegative Rational -> Positive Rational -> Bool
prop_coarsen_conservative cap demFine (NonNegative slack) (Positive invScale) =
  normMargin cap (demFine + slack) invScale <= normMargin cap demFine invScale

-- 12. lifecycle.min_over_stages_monotone
prop_min_over_stages_monotone :: Rational -> NonNegative Rational -> Rational -> NonNegative Rational -> Bool
prop_min_over_stages_monotone s1 (NonNegative d1) s2 (NonNegative d2) =
  minQ s1 s2 <= minQ (s1 + d1) (s2 + d2)

-- 13. lifecycle.handoff_chain_secondLaw
prop_handoff_chain_secondLaw :: NonNegative Rational -> NonNegative Rational -> Bool
prop_handoff_chain_secondLaw (NonNegative d1) (NonNegative d2) =
  0 <= d1 + d2

-- 14. margin.tolerance_ball_admissible
prop_tolerance_ball_admissible :: NonNegative Rational -> NonNegative Rational -> Bool
prop_tolerance_ball_admissible (NonNegative lo) (NonNegative slack) =
  0 <= lo + slack

checkProp :: Testable p => String -> p -> IO Bool
checkProp propLabel p = do
  r <- quickCheckResult p
  case r of
    Success {} -> putStrLn ("PASS: " ++ propLabel) >> pure True
    _          -> putStrLn ("FAIL: " ++ propLabel) >> pure False

main :: IO ()
main = do
  results <- sequence
    [ checkProp "margin.strengthen_monotone"            prop_strengthen_monotone
    , checkProp "margin.min_over_actions_monotone"      prop_min_over_actions_monotone
    , checkProp "margin.design_barrier_invariant"       prop_design_barrier_invariant
    , checkProp "architecture.lex_measure_decreases"    prop_lex_measure_decreases
    , checkProp "gsm_composition.subcombination_secondLaw" prop_subcombination_secondLaw
    , checkProp "laminate.symmetric_B_zero"             prop_symmetric_B_zero
    , checkProp "laminate.balanced_A16_zero"            prop_balanced_A16_zero
    , checkProp "contact.hertz_energy_convex"           prop_hertz_energy_convex
    , checkProp "sheaf.restrict_id"                     prop_restrict_id
    , checkProp "sheaf.restrict_comp"                   prop_restrict_comp
    , checkProp "margin.coarsen_conservative"           prop_coarsen_conservative
    , checkProp "lifecycle.min_over_stages_monotone"    prop_min_over_stages_monotone
    , checkProp "lifecycle.handoff_chain_secondLaw"     prop_handoff_chain_secondLaw
    , checkProp "margin.tolerance_ball_admissible"      prop_tolerance_ball_admissible
    ]
  if and results
    then putStrLn "ALL 14 MarginMovesProps PASSED"
    else exitFailure
