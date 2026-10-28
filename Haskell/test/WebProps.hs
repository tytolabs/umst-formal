-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# OPTIONS_GHC -Wno-orphans #-}
-- QuickCheck generators for library types live in this test executable; nothing imports it, so the orphan instances
-- cannot meet a second instance.
-- |
-- Runs the QuickCheck properties of UMST.Web and UMST.Web.WebMat (twins of Lean/Web.lean and Lean/Web/WebMat.lean)
-- on random exact rationals. The scalars are drawn on the grid k/20 for k in [-20, 40] and the hooks on the grid
-- k/20 for k in [0, 20], so the hypotheses of the implications hold on a share of the samples. A property tests its
-- statement on these samples and proves nothing; the proofs are the Lean, Coq and Agda twins.
-- Run: cabal test web-props
module Main where

import PropertyRunner (check, finish, newRunner)
import Test.QuickCheck
import UMST.Web
import UMST.Web.WebMat

grid :: Int -> Int -> Gen Rational
grid lo hi = (\k -> fromIntegral k / 20) <$> choose (lo, hi)

instance Arbitrary MonotoneHooks where
  arbitrary = MonotoneHooks <$> grid 0 20 <*> grid 0 20

instance Arbitrary WebStateTensor where
  arbitrary =
    WebStateTensor <$> grid (-20) 40 <*> grid 0 20 <*> grid 0 20 <*> grid 0 20 <*> grid 0 20
      <*> oneof [pure Nothing, Just <$> arbitrary]

newtype Tol = Tol Rational deriving (Show)

instance Arbitrary Tol where
  arbitrary = Tol <$> grid 0 10

newtype Temp = Temp Rational deriving (Show)

instance Arbitrary Temp where
  arbitrary = Temp <$> grid 1 40

main :: IO ()
main = do
  r <- newRunner
  check r prop_web_D_web_int_neutral
  check r prop_web_D_web_int_heavy
  check r prop_web_neutral_admissible
  check r prop_web_heavy_inadmissible
  check r (\(Temp t) w dS -> prop_web_rendering_single_bit_floor t w dS)
  check r (\(Temp t) ws dS -> prop_web_rendering_n_bit_floor t ws dS)
  check r (\(Temp t) w dS -> prop_web_landauer_rendering_embeds_physical t w dS)
  check r prop_web_D_web_int_nonneg_of_landauer_bound
  check r (\s (Tol e) -> prop_web_admissible_of_nonneg s e)
  check r (\s (Tol e) -> prop_web_webGateCheck_true_iff s e)
  check r (\(Tol e) -> prop_web_makeWebGateArrowWellTyped e)
  check r (\(Tol e) -> prop_web_webKleisliComposeWellTyped e)
  check r prop_web_accessibility_monotonic
  check r prop_web_transitionRespectsMonotone_accessibility
  check r prop_web_perf_budget_monotonic
  check r prop_web_monotoneBaseline_inBounds
  check r prop_web_monotoneDegraded_inBounds
  check r prop_web_monotone_transition_transitive
  check r prop_web_monotone_orthogonal_to_admissibility
  check r prop_web_D_web_int_neutralWithMonotone
  check r prop_web_neutral_with_monotone_admissible
  check r prop_web_monotone_transition_rejects_a11y_regression
  check r prop_web_transitionRespectsMonotone_trans_chained
  check r (\(Tol e) -> prop_webmat_hom_id_comp e)
  check r (\(Tol e) -> prop_webmat_hom_comp_id e)
  check r (\(Tol e) -> prop_webmat_hom_comp_assoc e)
  check r (\(Tol e) -> prop_webmat_proposal_map_id e)
  check r (\(Tol e) -> prop_webmat_proposal_map_comp e)
  check r prop_webmat_proposal_mapObj_comp
  check r (\(Tol e) -> prop_webmat_gateNT_def e)
  check r (\(Tol e) -> prop_webmat_gateNT_eq_makeWebGateArrow e)
  check r (\(Tol e) -> prop_webmat_gateNT_some_iff e)
  check r (\(Tol e) -> prop_webmat_gateNT_wellTyped e)
  check r (\(Tol e) -> prop_webmat_gateNT_natural_step e)
  check r (\(Tol e) -> prop_webmat_gateNT_natural e)
  check r (\(Tol e) -> prop_webmat_gateNT_on_mapObj e)
  check r prop_webmat_neutral_idHom
  check r prop_webmat_gateNT_rejects_heavy
  check r (\(Tol e) -> prop_webmat_ProposalPreserves_id e)
  check r prop_webmat_gateNT_accepts_neutral_id
  check r prop_webmat_proposal_gate_functoriality_neutral_gate
  check r prop_webmat_proposal_gate_functoriality_neutral_map
  check r (\(Tol e) -> prop_webmat_ProposalPreserves_const e)
  finish r
