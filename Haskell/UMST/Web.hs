-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- The informational web state; twin of Lean/Web.lean, Coq/Web.v and Agda/Web.agda. The definitions here are the
-- executable forms of the Lean definitions over exact rationals. Each Lean theorem has a LiquidHaskell proof: a
-- term whose refinement type (the @{-\@ … \@-}@ signature) states the theorem over these definitions, checked by the
-- LiquidHaskell plugin when the cabal library liquid-twins builds (formal-parity liquid-check); the rationals are
-- embedded as the reals of the SMT solver, where their field operations and order are the rational ones. Each
-- theorem also has a QuickCheck property @prop_*@, run on random rationals by @test/WebProps.hs@, which tests the
-- statement on samples and proves nothing. The entropy of the uniform bit (ln 2) is carried as the entropy drop @dS@
-- of the erasure, as in Agda/Process.agda.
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
  , rat
  , allRendered
  , bitCount
  , Proof
  , (&&&)
  , d_web_int_neutral
  , d_web_int_heavy
  , neutral_admissible
  , heavy_inadmissible
  , web_rendering_single_bit_floor
  , web_rendering_n_bit_floor
  , landauer_rendering_embeds_physical
  , d_web_int_nonneg_of_landauer_bound
  , admissible_of_nonneg
  , webGateCheck_true_iff
  , makeWebGateArrowWellTyped
  , webKleisliComposeWellTyped
  , web_kleisliComposeWellTyped
  , accessibility_monotonic
  , transitionRespectsMonotone_accessibility
  , perf_budget_monotonic
  , monotoneBaseline_inBounds
  , monotoneDegraded_inBounds
  , monotone_transition_transitive
  , monotone_orthogonal_to_admissibility
  , d_web_int_neutralWithMonotone
  , neutral_with_monotone_admissible
  , monotone_transition_rejects_a11y_regression
  , transitionRespectsMonotone_trans_chained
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

import Data.Ratio (Ratio)

-- The rationals are the reals of the solver: Rational's +, -, *, / and order are those of the field of rationals,
-- which the reals extend.
{-@ embed Ratio * as real @-}

-- | The rational of an integer literal. A literal of type Rational reaches the solver as an application of
-- fromInteger to a bignum constructor, which LiquidHaskell does not read as a number; an Int literal passed through
-- fromIntegral is read as that number, so every rational constant of a reflected definition is written with 'rat'.
{-@ reflect rat @-}
rat :: Int -> Ratio Integer
rat n = fromIntegral n

-- | Default complexity weight λ and Landauer rendering weight μ.
{-@ reflect defaultComplexityWeight @-}
defaultComplexityWeight :: Rational
defaultComplexityWeight = rat 1

{-@ reflect defaultLandauerWeight @-}
defaultLandauerWeight :: Rational
defaultLandauerWeight = rat 1

-- | Informational slack ε_int = 10⁻⁹ (Lean: 1 / (10 ^ 9 : ℕ)), written as the quotient of literals the solver reads.
{-@ reflect defaultIntTolerance @-}
defaultIntTolerance :: Rational
defaultIntTolerance = rat 1 / rat 1000000000

{-@ data MonotoneHooks = MonotoneHooks {accessibilityCoverage :: Rational, perfBudgetConsumed :: Rational} @-}
data MonotoneHooks = MonotoneHooks
  { accessibilityCoverage :: Rational
  , perfBudgetConsumed :: Rational
  }
  deriving (Eq, Show)

{-@ data WebStateTensor = WebStateTensor
      { intentFidelity :: Rational
      , complexityCost :: Rational
      , landauerRendering :: Rational
      , complexityWeight :: Rational
      , landauerWeight :: Rational
      , monotone :: Maybe MonotoneHooks
      } @-}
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
{-@ reflect dWebInt @-}
dWebInt :: WebStateTensor -> Rational
dWebInt s = intentFidelity s - complexityWeight s * complexityCost s - landauerWeight s * landauerRendering s

{-@ reflect isAdmissible @-}
isAdmissible :: WebStateTensor -> Rational -> Bool
isAdmissible s eps = dWebInt s >= negate eps

{-@ reflect informationalSecondLaw @-}
informationalSecondLaw :: WebStateTensor -> Rational -> Bool
informationalSecondLaw s eps = isAdmissible s eps

{-@ reflect neutral @-}
neutral :: WebStateTensor
neutral = WebStateTensor (rat 1) (rat 0) (rat 0) defaultComplexityWeight defaultLandauerWeight Nothing

{-@ reflect heavyPresentation @-}
heavyPresentation :: WebStateTensor
heavyPresentation = WebStateTensor (rat 1 / rat 2) (rat 6 / rat 10) (rat 1 / rat 2) defaultComplexityWeight defaultLandauerWeight Nothing

-- | The erase case of the one predicate for an erasure at temperature @t@ with work @w@ against an entropy drop
-- @dS@: dS ≤ w / t.
{-@ reflect renderingSecondLaw @-}
renderingSecondLaw :: Rational -> Rational -> Rational -> Bool
renderingSecondLaw t w dS = if t > rat 0 then dS <= w / t else False

{-@ reflect totalWork @-}
totalWork :: [Rational] -> Rational
totalWork [] = rat 0
totalWork (w : ws) = w + totalWork ws

-- | Whether every erasure of @ws@ at temperature @t@ against the entropy drop @dS@ satisfies the erase case.
{-@ reflect allRendered @-}
allRendered :: Rational -> [Rational] -> Rational -> Bool
allRendered _ [] _ = True
allRendered t (w : ws) dS = renderingSecondLaw t w dS && allRendered t ws dS

-- | The number of erasures, as a rational (Lean casts n : ℕ into ℝ).
{-@ reflect bitCount @-}
bitCount :: [Rational] -> Rational
bitCount [] = rat 0
bitCount (_ : ws) = rat 1 + bitCount ws

webWellTyped :: Rational -> WebKleisliArrow -> [WebStateTensor] -> Bool
webWellTyped eps f = all (\s -> maybe True (`isAdmissible` eps) (f s))

{-@ reflect webGateCheck @-}
webGateCheck :: WebStateTensor -> Rational -> Bool
webGateCheck s eps = isAdmissible s eps

{-@ reflect makeWebGateArrow @-}
makeWebGateArrow :: Rational -> (WebStateTensor -> WebStateTensor) -> WebKleisliArrow
makeWebGateArrow eps propose s = let s' = propose s in if webGateCheck s' eps then Just s' else Nothing

{-@ reflect webKleisliCompose @-}
webKleisliCompose :: WebKleisliArrow -> WebKleisliArrow -> WebKleisliArrow
webKleisliCompose f g s = case f s of
  Nothing -> Nothing
  Just s' -> g s'

{-@ reflect monotoneBaseline @-}
monotoneBaseline :: MonotoneHooks
monotoneBaseline = MonotoneHooks (rat 1) (rat 0)

{-@ reflect monotoneDegraded @-}
monotoneDegraded :: MonotoneHooks
monotoneDegraded = MonotoneHooks (rat 4 / rat 10) (rat 6 / rat 10)

{-@ reflect monotoneHooksInBounds @-}
monotoneHooksInBounds :: MonotoneHooks -> Bool
monotoneHooksInBounds h =
  rat 0 <= accessibilityCoverage h
    && accessibilityCoverage h <= rat 1
    && rat 0 <= perfBudgetConsumed h
    && perfBudgetConsumed h <= rat 1

{-@ reflect monotoneTransitionRespects @-}
monotoneTransitionRespects :: MonotoneHooks -> MonotoneHooks -> Bool
monotoneTransitionRespects prior next =
  monotoneHooksInBounds next
    && monotoneHooksInBounds prior
    && accessibilityCoverage prior <= accessibilityCoverage next
    && perfBudgetConsumed prior <= perfBudgetConsumed next

{-@ reflect transitionRespectsMonotone @-}
transitionRespectsMonotone :: WebStateTensor -> WebStateTensor -> Bool
transitionRespectsMonotone prior next = case (monotone prior, monotone next) of
  (Just p, Just n) -> monotoneTransitionRespects p n
  _ -> True

{-@ reflect neutralWithMonotone @-}
neutralWithMonotone :: WebStateTensor
neutralWithMonotone = WebStateTensor (rat 1) (rat 0) (rat 0) defaultComplexityWeight defaultLandauerWeight (Just monotoneBaseline)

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

-- ---------------------------------------------------------------------------------------------------------------
-- The proofs. Each term below proves the Lean theorem of the same name; its refinement signature is the statement,
-- and a hypothesis is an argument whose refinement is the assumed proposition.
-- ---------------------------------------------------------------------------------------------------------------

-- | A proof term: the unit value, whose refinement carries the proposition.
type Proof = ()

-- | Both proofs: the facts of the second argument join those of the first.
{-@ (&&&) :: p:Proof -> q:Proof -> Proof @-}
(&&&) :: Proof -> Proof -> Proof
p &&& _ = p

infixl 3 &&&

{-@ d_web_int_neutral :: { dWebInt neutral == rat 1 } @-}
d_web_int_neutral :: Proof
d_web_int_neutral = ()

{-@ d_web_int_heavy :: { dWebInt heavyPresentation == rat 0 - rat 6 / rat 10 } @-}
d_web_int_heavy :: Proof
d_web_int_heavy = ()

{-@ neutral_admissible :: { isAdmissible neutral defaultIntTolerance } @-}
neutral_admissible :: Proof
neutral_admissible = ()

{-@ heavy_inadmissible :: { not (isAdmissible heavyPresentation defaultIntTolerance) } @-}
heavy_inadmissible :: Proof
heavy_inadmissible = ()

{-@ web_rendering_single_bit_floor
      :: t:Rational -> w:Rational -> dS:Rational -> {_:() | renderingSecondLaw t w dS } -> { w >= t * dS } @-}
web_rendering_single_bit_floor :: Rational -> Rational -> Rational -> Proof -> Proof
web_rendering_single_bit_floor _ _ _ _ = ()

{-@ web_rendering_n_bit_floor
      :: t:Rational -> ws:[Rational] -> dS:Rational -> {_:() | allRendered t ws dS }
      -> { totalWork ws >= bitCount ws * (t * dS) } @-}
web_rendering_n_bit_floor :: Rational -> [Rational] -> Rational -> Proof -> Proof
web_rendering_n_bit_floor _ [] _ _ = ()
web_rendering_n_bit_floor t (w : ws) dS _ =
  web_rendering_single_bit_floor t w dS () &&& web_rendering_n_bit_floor t ws dS ()

{-@ landauer_rendering_embeds_physical
      :: t:Rational -> w:Rational -> dS:Rational -> {_:() | renderingSecondLaw t w dS } -> { t * dS <= w } @-}
landauer_rendering_embeds_physical :: Rational -> Rational -> Rational -> Proof -> Proof
landauer_rendering_embeds_physical t w dS h = web_rendering_single_bit_floor t w dS h

{-@ d_web_int_nonneg_of_landauer_bound
      :: s:WebStateTensor
      -> {_:() | 0 <= intentFidelity s }
      -> {_:() | complexityWeight s * complexityCost s <= intentFidelity s }
      -> {_:() | landauerWeight s * landauerRendering s <= intentFidelity s - complexityWeight s * complexityCost s }
      -> { 0 <= dWebInt s } @-}
d_web_int_nonneg_of_landauer_bound :: WebStateTensor -> Proof -> Proof -> Proof -> Proof
d_web_int_nonneg_of_landauer_bound _ _ _ _ = ()

{-@ admissible_of_nonneg
      :: s:WebStateTensor -> {_:() | 0 <= dWebInt s } -> eps:Rational -> {_:() | 0 <= eps } -> { isAdmissible s eps } @-}
admissible_of_nonneg :: WebStateTensor -> Proof -> Rational -> Proof -> Proof
admissible_of_nonneg _ _ _ _ = ()

{-@ webGateCheck_true_iff :: s:WebStateTensor -> eps:Rational -> { webGateCheck s eps <=> isAdmissible s eps } @-}
webGateCheck_true_iff :: WebStateTensor -> Rational -> Proof
webGateCheck_true_iff _ _ = ()

{-@ makeWebGateArrowWellTyped
      :: eps:Rational -> propose:(WebStateTensor -> WebStateTensor) -> s:WebStateTensor -> s':WebStateTensor
      -> {_:() | makeWebGateArrow eps propose s == Just s' } -> { isAdmissible s' eps } @-}
makeWebGateArrowWellTyped
  :: Rational -> (WebStateTensor -> WebStateTensor) -> WebStateTensor -> WebStateTensor -> Proof -> Proof
makeWebGateArrowWellTyped _ _ _ _ _ = ()

{-@ webKleisliComposeWellTyped
      :: eps:Rational -> f:WebKleisliArrow -> g:WebKleisliArrow
      -> (x:WebStateTensor -> y:WebStateTensor -> {_:() | f x == Just y } -> { isAdmissible y eps })
      -> (x:WebStateTensor -> y:WebStateTensor -> {_:() | g x == Just y } -> { isAdmissible y eps })
      -> s:WebStateTensor -> s'':WebStateTensor
      -> {_:() | webKleisliCompose f g s == Just s'' } -> { isAdmissible s'' eps } @-}
webKleisliComposeWellTyped
  :: Rational
  -> WebKleisliArrow
  -> WebKleisliArrow
  -> (WebStateTensor -> WebStateTensor -> Proof -> Proof)
  -> (WebStateTensor -> WebStateTensor -> Proof -> Proof)
  -> WebStateTensor
  -> WebStateTensor
  -> Proof
  -> Proof
webKleisliComposeWellTyped _ f _ _ hg s s'' _ = case f s of
  Nothing -> ()
  Just s' -> hg s' s'' ()

{-@ web_kleisliComposeWellTyped
      :: eps:Rational -> f:WebKleisliArrow -> g:WebKleisliArrow
      -> (x:WebStateTensor -> y:WebStateTensor -> {_:() | f x == Just y } -> { isAdmissible y eps })
      -> (x:WebStateTensor -> y:WebStateTensor -> {_:() | g x == Just y } -> { isAdmissible y eps })
      -> s:WebStateTensor -> s'':WebStateTensor
      -> {_:() | webKleisliCompose f g s == Just s'' } -> { isAdmissible s'' eps } @-}
web_kleisliComposeWellTyped
  :: Rational
  -> WebKleisliArrow
  -> WebKleisliArrow
  -> (WebStateTensor -> WebStateTensor -> Proof -> Proof)
  -> (WebStateTensor -> WebStateTensor -> Proof -> Proof)
  -> WebStateTensor
  -> WebStateTensor
  -> Proof
  -> Proof
web_kleisliComposeWellTyped = webKleisliComposeWellTyped

{-@ accessibility_monotonic
      :: p:MonotoneHooks -> n:MonotoneHooks -> {_:() | monotoneTransitionRespects p n }
      -> { accessibilityCoverage p <= accessibilityCoverage n } @-}
accessibility_monotonic :: MonotoneHooks -> MonotoneHooks -> Proof -> Proof
accessibility_monotonic _ _ _ = ()

{-@ transitionRespectsMonotone_accessibility
      :: prior:WebStateTensor -> next:WebStateTensor -> p:MonotoneHooks -> n:MonotoneHooks
      -> {_:() | monotone prior == Just p } -> {_:() | monotone next == Just n } -> {_:() | transitionRespectsMonotone prior next }
      -> { accessibilityCoverage p <= accessibilityCoverage n } @-}
transitionRespectsMonotone_accessibility
  :: WebStateTensor -> WebStateTensor -> MonotoneHooks -> MonotoneHooks -> Proof -> Proof -> Proof -> Proof
transitionRespectsMonotone_accessibility _ _ p n _ _ _ = accessibility_monotonic p n ()

{-@ perf_budget_monotonic
      :: p:MonotoneHooks -> n:MonotoneHooks -> {_:() | monotoneTransitionRespects p n }
      -> { perfBudgetConsumed p <= perfBudgetConsumed n } @-}
perf_budget_monotonic :: MonotoneHooks -> MonotoneHooks -> Proof -> Proof
perf_budget_monotonic _ _ _ = ()

{-@ monotoneBaseline_inBounds :: { monotoneHooksInBounds monotoneBaseline } @-}
monotoneBaseline_inBounds :: Proof
monotoneBaseline_inBounds = ()

{-@ monotoneDegraded_inBounds :: { monotoneHooksInBounds monotoneDegraded } @-}
monotoneDegraded_inBounds :: Proof
monotoneDegraded_inBounds = ()

{-@ monotone_transition_transitive
      :: a:MonotoneHooks -> b:MonotoneHooks -> c:MonotoneHooks
      -> {_:() | monotoneTransitionRespects a b } -> {_:() | monotoneTransitionRespects b c }
      -> { monotoneTransitionRespects a c } @-}
monotone_transition_transitive :: MonotoneHooks -> MonotoneHooks -> MonotoneHooks -> Proof -> Proof -> Proof
monotone_transition_transitive _ _ _ _ _ = ()

{-@ monotone_orthogonal_to_admissibility
      :: { isAdmissible neutral defaultIntTolerance
           && not (isAdmissible heavyPresentation defaultIntTolerance)
           && monotoneHooksInBounds monotoneDegraded } @-}
monotone_orthogonal_to_admissibility :: Proof
monotone_orthogonal_to_admissibility = neutral_admissible &&& heavy_inadmissible &&& monotoneDegraded_inBounds

{-@ d_web_int_neutralWithMonotone :: { dWebInt neutralWithMonotone == dWebInt neutral } @-}
d_web_int_neutralWithMonotone :: Proof
d_web_int_neutralWithMonotone = ()

{-@ neutral_with_monotone_admissible :: { isAdmissible neutralWithMonotone defaultIntTolerance } @-}
neutral_with_monotone_admissible :: Proof
neutral_with_monotone_admissible = d_web_int_neutralWithMonotone &&& neutral_admissible

{-@ monotone_transition_rejects_a11y_regression
      :: { not (monotoneTransitionRespects monotoneBaseline (MonotoneHooks (rat 1 / rat 2) (rat 0))) } @-}
monotone_transition_rejects_a11y_regression :: Proof
monotone_transition_rejects_a11y_regression = ()

{-@ transitionRespectsMonotone_trans_chained
      :: s:WebStateTensor -> s':WebStateTensor -> s'':WebStateTensor
      -> p:MonotoneHooks -> m:MonotoneHooks -> n:MonotoneHooks
      -> {_:() | monotone s == Just p } -> {_:() | monotone s' == Just m } -> {_:() | monotone s'' == Just n }
      -> {_:() | transitionRespectsMonotone s s' } -> {_:() | transitionRespectsMonotone s' s'' }
      -> { transitionRespectsMonotone s s'' } @-}
transitionRespectsMonotone_trans_chained
  :: WebStateTensor
  -> WebStateTensor
  -> WebStateTensor
  -> MonotoneHooks
  -> MonotoneHooks
  -> MonotoneHooks
  -> Proof
  -> Proof
  -> Proof
  -> Proof
  -> Proof
  -> Proof
transitionRespectsMonotone_trans_chained _ _ _ p m n _ _ _ _ _ = monotone_transition_transitive p m n () ()
