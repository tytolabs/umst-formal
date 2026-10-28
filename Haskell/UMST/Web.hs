-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- |
-- The informational web state; twin of Lean/Web.lean, Coq/Web.v and Agda/Web.agda. The definitions here are the
-- executable forms of the Lean definitions over exact rationals; each Lean theorem has a QuickCheck property
-- @prop_*@ (a Boolean of its arguments, run on random rationals by @test/WebProps.hs@). A property tests the
-- statement on samples and proves nothing; the proofs are the Lean, Coq and Agda twins. The entropy of the uniform
-- bit (ln 2) is carried as the entropy drop @dS@ of the erasure, as in Agda/Process.agda.
module UMST.Web
  ( MonotoneHooks (..)
  , WebStateTensor (..)
  , WebKleisliArrow
  , defaultComplexityWeight
  , defaultLandauerWeight
  , defaultIntTolerance
  , dWebInt
  , isAdmissible
  , informationalSecondLaw
  , neutral
  , heavyPresentation
  , renderingSecondLaw
  , totalWork
  , webWellTyped
  , webGateCheck
  , makeWebGateArrow
  , webKleisliCompose
  , monotoneBaseline
  , monotoneDegraded
  , monotoneHooksInBounds
  , monotoneTransitionRespects
  , transitionRespectsMonotone
  , neutralWithMonotone
  , webMonotoneWellTyped
  , prop_web_D_web_int_neutral
  , prop_web_D_web_int_heavy
  , prop_web_neutral_admissible
  , prop_web_heavy_inadmissible
  , prop_web_rendering_single_bit_floor
  , prop_web_rendering_n_bit_floor
  , prop_web_landauer_rendering_embeds_physical
  , prop_web_D_web_int_nonneg_of_landauer_bound
  , prop_web_admissible_of_nonneg
  , prop_web_webGateCheck_true_iff
  , prop_web_makeWebGateArrowWellTyped
  , prop_web_webKleisliComposeWellTyped
  , prop_web_accessibility_monotonic
  , prop_web_transitionRespectsMonotone_accessibility
  , prop_web_perf_budget_monotonic
  , prop_web_monotoneBaseline_inBounds
  , prop_web_monotoneDegraded_inBounds
  , prop_web_monotone_transition_transitive
  , prop_web_monotone_orthogonal_to_admissibility
  , prop_web_D_web_int_neutralWithMonotone
  , prop_web_neutral_with_monotone_admissible
  , prop_web_monotone_transition_rejects_a11y_regression
  , prop_web_transitionRespectsMonotone_trans_chained
  ) where

-- | Default complexity weight λ and Landauer rendering weight μ.
defaultComplexityWeight, defaultLandauerWeight :: Rational
defaultComplexityWeight = 1
defaultLandauerWeight = 1

-- | Informational slack ε_int = 10⁻⁹.
defaultIntTolerance :: Rational
defaultIntTolerance = 1 / 10 ^ (9 :: Int)

data MonotoneHooks = MonotoneHooks
  { accessibilityCoverage :: Rational
  , perfBudgetConsumed :: Rational
  }
  deriving (Eq, Show)

data WebStateTensor = WebStateTensor
  { intentFidelity :: Rational
  , complexityCost :: Rational
  , landauerRendering :: Rational
  , complexityWeight :: Rational
  , landauerWeight :: Rational
  , monotone :: Maybe MonotoneHooks
  }
  deriving (Eq, Show)

type WebKleisliArrow = WebStateTensor -> Maybe WebStateTensor

-- | 𝒟_web_int = ΔIntentFidelity − λ·ΔComplexityCost − μ·LandauerRenderingCost.
dWebInt :: WebStateTensor -> Rational
dWebInt s = intentFidelity s - complexityWeight s * complexityCost s - landauerWeight s * landauerRendering s

isAdmissible :: WebStateTensor -> Rational -> Bool
isAdmissible s eps = dWebInt s >= negate eps

informationalSecondLaw :: WebStateTensor -> Rational -> Bool
informationalSecondLaw = isAdmissible

neutral :: WebStateTensor
neutral = WebStateTensor 1 0 0 defaultComplexityWeight defaultLandauerWeight Nothing

heavyPresentation :: WebStateTensor
heavyPresentation = WebStateTensor (1 / 2) (6 / 10) (1 / 2) defaultComplexityWeight defaultLandauerWeight Nothing

-- | The erase case of the one predicate for an erasure at temperature @t@ with work @w@ against an entropy drop
-- @dS@: dS ≤ w / t.
renderingSecondLaw :: Rational -> Rational -> Rational -> Bool
renderingSecondLaw t w dS = t > 0 && dS <= w / t

totalWork :: [Rational] -> Rational
totalWork = sum

webWellTyped :: Rational -> WebKleisliArrow -> [WebStateTensor] -> Bool
webWellTyped eps f = all (\s -> maybe True (`isAdmissible` eps) (f s))

webGateCheck :: WebStateTensor -> Rational -> Bool
webGateCheck = isAdmissible

makeWebGateArrow :: Rational -> (WebStateTensor -> WebStateTensor) -> WebKleisliArrow
makeWebGateArrow eps propose s = let s' = propose s in if webGateCheck s' eps then Just s' else Nothing

webKleisliCompose :: WebKleisliArrow -> WebKleisliArrow -> WebKleisliArrow
webKleisliCompose f g s = f s >>= g

monotoneBaseline, monotoneDegraded :: MonotoneHooks
monotoneBaseline = MonotoneHooks 1 0
monotoneDegraded = MonotoneHooks (4 / 10) (6 / 10)

monotoneHooksInBounds :: MonotoneHooks -> Bool
monotoneHooksInBounds h =
  0 <= accessibilityCoverage h && accessibilityCoverage h <= 1 && 0 <= perfBudgetConsumed h && perfBudgetConsumed h <= 1

monotoneTransitionRespects :: MonotoneHooks -> MonotoneHooks -> Bool
monotoneTransitionRespects prior next =
  monotoneHooksInBounds next
    && monotoneHooksInBounds prior
    && accessibilityCoverage prior <= accessibilityCoverage next
    && perfBudgetConsumed prior <= perfBudgetConsumed next

transitionRespectsMonotone :: WebStateTensor -> WebStateTensor -> Bool
transitionRespectsMonotone prior next = case (monotone prior, monotone next) of
  (Just p, Just n) -> monotoneTransitionRespects p n
  _ -> True

neutralWithMonotone :: WebStateTensor
neutralWithMonotone = neutral {monotone = Just monotoneBaseline}

webMonotoneWellTyped :: WebKleisliArrow -> [WebStateTensor] -> Bool
webMonotoneWellTyped f = all (\s -> maybe True (transitionRespectsMonotone s) (f s))

implies :: Bool -> Bool -> Bool
implies a b = not a || b

prop_web_D_web_int_neutral :: Bool
prop_web_D_web_int_neutral = dWebInt neutral == 1

prop_web_D_web_int_heavy :: Bool
prop_web_D_web_int_heavy = dWebInt heavyPresentation == negate (6 / 10)

prop_web_neutral_admissible :: Bool
prop_web_neutral_admissible = isAdmissible neutral defaultIntTolerance

prop_web_heavy_inadmissible :: Bool
prop_web_heavy_inadmissible = not (isAdmissible heavyPresentation defaultIntTolerance)

prop_web_rendering_single_bit_floor :: Rational -> Rational -> Rational -> Bool
prop_web_rendering_single_bit_floor t w dS = renderingSecondLaw t w dS `implies` (w >= t * dS)

prop_web_rendering_n_bit_floor :: Rational -> [Rational] -> Rational -> Bool
prop_web_rendering_n_bit_floor t ws dS =
  all (\w -> renderingSecondLaw t w dS) ws `implies` (totalWork ws >= fromIntegral (length ws) * (t * dS))

prop_web_landauer_rendering_embeds_physical :: Rational -> Rational -> Rational -> Bool
prop_web_landauer_rendering_embeds_physical t w dS = renderingSecondLaw t w dS `implies` (t * dS <= w)

prop_web_D_web_int_nonneg_of_landauer_bound :: WebStateTensor -> Bool
prop_web_D_web_int_nonneg_of_landauer_bound s =
  ( 0 <= intentFidelity s
      && complexityWeight s * complexityCost s <= intentFidelity s
      && landauerWeight s * landauerRendering s <= intentFidelity s - complexityWeight s * complexityCost s
  )
    `implies` (0 <= dWebInt s)

prop_web_admissible_of_nonneg :: WebStateTensor -> Rational -> Bool
prop_web_admissible_of_nonneg s eps = (0 <= dWebInt s && 0 <= eps) `implies` isAdmissible s eps

prop_web_webGateCheck_true_iff :: WebStateTensor -> Rational -> Bool
prop_web_webGateCheck_true_iff s eps = webGateCheck s eps == (dWebInt s >= negate eps)

prop_web_makeWebGateArrowWellTyped :: Rational -> WebStateTensor -> WebStateTensor -> Bool
prop_web_makeWebGateArrowWellTyped eps target s = webWellTyped eps (makeWebGateArrow eps (const target)) [s]

prop_web_webKleisliComposeWellTyped :: Rational -> WebStateTensor -> WebStateTensor -> WebStateTensor -> Bool
prop_web_webKleisliComposeWellTyped eps a b s =
  let f = makeWebGateArrow eps (const a)
      g = makeWebGateArrow eps (const b)
   in webWellTyped eps (webKleisliCompose f g) [s]

prop_web_accessibility_monotonic :: MonotoneHooks -> MonotoneHooks -> Bool
prop_web_accessibility_monotonic p n =
  monotoneTransitionRespects p n `implies` (accessibilityCoverage p <= accessibilityCoverage n)

prop_web_transitionRespectsMonotone_accessibility :: WebStateTensor -> MonotoneHooks -> MonotoneHooks -> Bool
prop_web_transitionRespectsMonotone_accessibility s p n =
  transitionRespectsMonotone (s {monotone = Just p}) (s {monotone = Just n})
    `implies` (accessibilityCoverage p <= accessibilityCoverage n)

prop_web_perf_budget_monotonic :: MonotoneHooks -> MonotoneHooks -> Bool
prop_web_perf_budget_monotonic p n =
  monotoneTransitionRespects p n `implies` (perfBudgetConsumed p <= perfBudgetConsumed n)

prop_web_monotoneBaseline_inBounds :: Bool
prop_web_monotoneBaseline_inBounds = monotoneHooksInBounds monotoneBaseline

prop_web_monotoneDegraded_inBounds :: Bool
prop_web_monotoneDegraded_inBounds = monotoneHooksInBounds monotoneDegraded

prop_web_monotone_transition_transitive :: MonotoneHooks -> MonotoneHooks -> MonotoneHooks -> Bool
prop_web_monotone_transition_transitive a b c =
  (monotoneTransitionRespects a b && monotoneTransitionRespects b c) `implies` monotoneTransitionRespects a c

prop_web_monotone_orthogonal_to_admissibility :: Bool
prop_web_monotone_orthogonal_to_admissibility =
  isAdmissible neutral defaultIntTolerance
    && not (isAdmissible heavyPresentation defaultIntTolerance)
    && monotoneHooksInBounds monotoneDegraded

prop_web_D_web_int_neutralWithMonotone :: Bool
prop_web_D_web_int_neutralWithMonotone = dWebInt neutralWithMonotone == dWebInt neutral

prop_web_neutral_with_monotone_admissible :: Bool
prop_web_neutral_with_monotone_admissible = isAdmissible neutralWithMonotone defaultIntTolerance

prop_web_monotone_transition_rejects_a11y_regression :: Bool
prop_web_monotone_transition_rejects_a11y_regression =
  not (monotoneTransitionRespects monotoneBaseline monotoneBaseline {accessibilityCoverage = 1 / 2})

prop_web_transitionRespectsMonotone_trans_chained
  :: WebStateTensor -> MonotoneHooks -> MonotoneHooks -> MonotoneHooks -> Bool
prop_web_transitionRespectsMonotone_trans_chained s p m n =
  let a = s {monotone = Just p}
      b = s {monotone = Just m}
      c = s {monotone = Just n}
   in (transitionRespectsMonotone a b && transitionRespectsMonotone b c) `implies` transitionRespectsMonotone a c
