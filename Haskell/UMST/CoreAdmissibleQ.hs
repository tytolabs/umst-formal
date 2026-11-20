-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--ple-with-undecided-guards" @-}
-- |
-- Module      : UMST.CoreAdmissibleQ
-- Description : The transition case of the second law over the exact rationals: twin of Lean/Core/Gate.lean
--               CoreAdmissible (massDensity and clausiusDuhem), with Coq/Core/Gate.v and Agda/Core/Gate.agda.
--
-- A state is a density and a free energy, both exact rationals. 'coreAdmissibleQ' is the conjunction of the two
-- fields of Lean's CoreAdmissible: the density changes by at most the mass tolerance (|rho_new - rho_old| <= 100, the
-- SSOT delta-mass of every language) and the free energy does not rise (psi_new <= psi_old). The predicate of the
-- second law is Lean's; this module gives its exact Haskell carrier and no second law of its own. Each theorem is a
-- LiquidHaskell proof (checked when the cabal library liquid-twins builds): the passive route, where a step that
-- dissipates d is admissible exactly when d >= 0 (twin of passive_secondLaw_iff), and the relaxation to the natural
-- state, admissible exactly when the stored free energy is >= 0 (twin of relaxation_stored_nonneg). The Double
-- functions of "UMST.Core" and "UMST.Concrete" remain the runtime edge; test/PassiveRouteProps.hs states the
-- tolerance outside which they agree with this exact carrier.
module UMST.CoreAdmissibleQ
  ( QNum
  , QState (..)
  , ratQ
  , ratQ_zero
  , deltaMassQ
  , absQ
  , massDensityQ
  , clausiusDuhemQ
  , coreAdmissibleQ
  , passiveBalanceQ
  , dissipatingStepQ
  , relaxedStateQ
  , passive_secondLawQ_iff
  , passive_balance_secondLawQ_iff
  , relaxation_secondLawQ_iff
  , admissible_relaxation_nonnegQ
  , deltaMassQ_is_the_core_constant
  , massDensityQ_iff
  , mass_ball_edge_admitted
  , mass_ball_outside_refused
  , coreAdmissibleQ_outside_ball_refused
  ) where

import Data.Ratio (Ratio)

{-@ embed Ratio * as real @-}

-- | A state of the gate: its density and its free energy.
-- | The exact rationals, the carrier of every field here.
type QNum = Ratio Integer

{-@ data QState = QState {qDensity :: QNum, qFreeEnergy :: QNum} @-}
data QState = QState {qDensity :: QNum, qFreeEnergy :: QNum}

-- | The rational of an integer literal: a literal of type Rational reaches the solver as an application of
-- fromInteger to a bignum constructor, which LiquidHaskell does not read as a number, and an Int literal passed
-- through fromIntegral is read as that number (as 'rat' of UMST.Web).
{-@ reflect ratQ @-}
ratQ :: Int -> QNum
ratQ n = fromIntegral n

-- | The value of the two literals the gate reads.
{-@ ratQ_zero :: { ratQ 0 == 0 } @-}
ratQ_zero :: ()
ratQ_zero = ()

{-@ ratQ_hundred :: { ratQ 100 == 100 } @-}
ratQ_hundred :: ()
ratQ_hundred = ()

-- | The mass tolerance of the gate: the exact 100 of the SSOT delta-mass.
{-@ reflect deltaMassQ @-}
deltaMassQ :: Rational
deltaMassQ = ratQ 100

{-@ reflect absQ @-}
absQ :: Rational -> Rational
absQ x = if x >= ratQ 0 then x else ratQ 0 - x

-- | |x| <= c exactly when x <= c and -x <= c (the branch of absQ decided by the sign of x).
{-@ absQ_le :: x:QNum -> c:QNum -> { absQ x <= c <=> (x <= c && 0 - x <= c) } @-}
absQ_le :: QNum -> QNum -> ()
absQ_le x _ = if x >= ratQ 0 then () else ()

-- | CoreAdmissible.massDensity: the density changes by at most the mass tolerance.
{-@ reflect massDensityQ @-}
massDensityQ :: QState -> QState -> Bool
massDensityQ old new = absQ (qDensity new - qDensity old) <= deltaMassQ

-- | CoreAdmissible.clausiusDuhem: the free energy does not rise.
{-@ reflect clausiusDuhemQ @-}
clausiusDuhemQ :: QState -> QState -> Bool
clausiusDuhemQ old new = qFreeEnergy new <= qFreeEnergy old

-- | The transition case of the second law on a step from @old@ to @new@ (the two fields of CoreAdmissible).
{-@ reflect coreAdmissibleQ @-}
coreAdmissibleQ :: QState -> QState -> Bool
coreAdmissibleQ old new = massDensityQ old new && clausiusDuhemQ old new

-- | The passive balance of a step dissipating @d@: the free energy changes by -d (no power supplied).
{-@ reflect passiveBalanceQ @-}
passiveBalanceQ :: QState -> QState -> QNum -> Bool
passiveBalanceQ old new d = qFreeEnergy new - qFreeEnergy old + d == ratQ 0

-- | The passive step from @old@ that dissipates @d@: the free energy falls by @d@ and the density stays.
{-@ reflect dissipatingStepQ @-}
dissipatingStepQ :: QState -> Rational -> QState
dissipatingStepQ old d = QState (qDensity old) (qFreeEnergy old - d)

-- | The natural state at density @rho'@: free energy zero.
{-@ reflect relaxedStateQ @-}
relaxedStateQ :: Rational -> QState
relaxedStateQ rho' = QState rho' (ratQ 0)

{-@ stepFields :: old:QState -> d:QNum
      -> { qDensity (dissipatingStepQ old d) == qDensity old && qFreeEnergy (dissipatingStepQ old d) == qFreeEnergy old - d } @-}
stepFields :: QState -> QNum -> ()
stepFields (QState _ _) _ = ()

{-@ relaxedFields :: rho':QNum
      -> { qDensity (relaxedStateQ rho') == rho' && qFreeEnergy (relaxedStateQ rho') == 0 } @-}
relaxedFields :: QNum -> ()
relaxedFields _ = case ratQ_zero of () -> ()

-- | Twin of passive_secondLaw_iff on the step that dissipates @d@: admissible exactly when d >= 0.
{-@ passive_secondLawQ_iff
      :: old:QState -> d:Rational -> { coreAdmissibleQ old (dissipatingStepQ old d) <=> d >= ratQ 0 } @-}
passive_secondLawQ_iff :: QState -> Rational -> ()
passive_secondLawQ_iff (QState r f) d = case stepFields (QState r f) d of () -> case ratQ_zero of () -> case ratQ_hundred of () -> absQ_le (r - r) deltaMassQ

-- | Twin of passive_secondLaw_iff on a passive balance: inside the mass ball, a step whose free energy changes by
-- -d (Δψ + d = 0) is admissible exactly when d >= 0.
{-@ passive_balance_secondLawQ_iff
      :: old:QState -> new:QState -> d:Rational
      -> { massDensityQ old new && passiveBalanceQ old new d
           => (coreAdmissibleQ old new <=> d >= ratQ 0) } @-}
passive_balance_secondLawQ_iff :: QState -> QState -> Rational -> ()
passive_balance_secondLawQ_iff _ _ _ = ()

-- | Twin of relaxation_stored_nonneg: inside the mass ball, the relaxation of a stored free energy @psi@ to the
-- natural state is admissible exactly when psi >= 0.
{-@ relaxation_secondLawQ_iff
      :: rho:Rational -> rho':Rational -> psi:Rational
      -> { massDensityQ (QState rho psi) (relaxedStateQ rho')
           => (coreAdmissibleQ (QState rho psi) (relaxedStateQ rho') <=> psi >= ratQ 0) } @-}
relaxation_secondLawQ_iff :: Rational -> Rational -> Rational -> ()
relaxation_secondLawQ_iff rho rho' _ = case relaxedFields rho' of () -> case ratQ_zero of () -> case ratQ_hundred of () -> absQ_le (rho' - rho) deltaMassQ

-- | The direction of relaxation_secondLawQ_iff that needs no mass hypothesis: an admissible relaxation of a stored
-- free energy @psi@ to the natural state has psi >= 0 (the mass condition is a conjunct of admissibility).
{-@ admissible_relaxation_nonnegQ
      :: rho:QNum -> rho':QNum -> psi:QNum
      -> { coreAdmissibleQ (QState rho psi) (relaxedStateQ rho') => psi >= ratQ 0 } @-}
admissible_relaxation_nonnegQ :: QNum -> QNum -> QNum -> ()
admissible_relaxation_nonnegQ rho rho' psi = case relaxedFields rho' of
  () -> case ratQ_zero of () -> case relaxation_secondLawQ_iff rho rho' psi of () -> ()

-- | The mass tolerance is the exact 100 of the SSOT delta-mass: a proof, so a tolerance edited in 'deltaMassQ' is a
-- Liquid Type Mismatch here (the property prop_delta_mass_is_the_core_constant reads the same constant in Double).
{-@ deltaMassQ_is_the_core_constant :: { deltaMassQ == ratQ 100 } @-}
deltaMassQ_is_the_core_constant :: ()
deltaMassQ_is_the_core_constant = ()

-- | The mass ball is exactly |rho_new - rho_old| <= 100, the two one-sided bounds: a ball widened by one, narrowed or
-- shifted fails this refinement (the planted faults of HASKELL-SECONDLAW-TRANSITION-OVER-RATIONAL).
{-@ massDensityQ_iff
      :: old:QState -> new:QState
      -> { massDensityQ old new <=> (qDensity new - qDensity old <= ratQ 100 && qDensity old - qDensity new <= ratQ 100) } @-}
massDensityQ_iff :: QState -> QState -> ()
massDensityQ_iff old new = case ratQ_zero of () -> case ratQ_hundred of () -> absQ_le (qDensity new - qDensity old) deltaMassQ

-- | The edge of the ball is admitted: a density change of exactly 100 passes the mass condition.
{-@ mass_ball_edge_admitted
      :: old:QState -> new:QState -> { qDensity new - qDensity old == ratQ 100 => massDensityQ old new } @-}
mass_ball_edge_admitted :: QState -> QState -> ()
mass_ball_edge_admitted old new = massDensityQ_iff old new

-- | Outside the ball is refused: any density change above 100 (100 + 1/100 included) fails the mass condition.
{-@ mass_ball_outside_refused
      :: old:QState -> new:QState -> { qDensity new - qDensity old > ratQ 100 => not (massDensityQ old new) } @-}
mass_ball_outside_refused :: QState -> QState -> ()
mass_ball_outside_refused old new = massDensityQ_iff old new

-- | The transition case refuses a step outside the ball whatever the free energy does.
{-@ coreAdmissibleQ_outside_ball_refused
      :: old:QState -> new:QState -> { qDensity new - qDensity old > ratQ 100 => not (coreAdmissibleQ old new) } @-}
coreAdmissibleQ_outside_ball_refused :: QState -> QState -> ()
coreAdmissibleQ_outside_ball_refused old new = massDensityQ_iff old new
