-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | UMST.PhiChannelsQ (FORMAL-MULTICHANNEL-PARITY):
-- LiquidHaskell refinement twin of Lean/ConvexPhiChannels.lean,
-- Coq/ConvexPhiChannels.v, and Agda/ConvexPhiChannels.agda.
--
-- Proves multi-channel non-negative dissipation, passive and supplied
-- inequality second-law admission, Prony arm dissipation power identity,
-- Prony series non-negativity, and Prony viscoelastic second-law admission
-- over the exact rationals.

module UMST.PhiChannelsQ
  ( PronyArm (..)
  , channelMassOk
  , channelStepAdmissible
  , allNonnegQ
  , multiDissipationPowerQ
  , multiDissipationNonneg
  , inequalitySecondLaw
  , suppliedInequalitySecondLaw
  , multiSecondLaw
  , pronyArmPowerQ
  , pronyArmValidQ
  , allPronyArmsValidQ
  , pronyDissipationPowerQ
  , pronyDissipationPowerEq
  , pronyDissipationNonneg
  , pronySecondLaw
  ) where

import UMST.CoreAdmissibleQ (QNum, QState (..), coreAdmissibleQ, massDensityQ, ratQ)

{-@ reflect channelMassOk @-}
channelMassOk :: QState -> QState -> Bool
channelMassOk = massDensityQ

{-@ reflect channelStepAdmissible @-}
channelStepAdmissible :: QState -> QState -> Bool
channelStepAdmissible = coreAdmissibleQ

-- | One Maxwell (Prony) viscoelastic arm: modulus E, relaxation time tau, viscous rate x.
{-@ data PronyArm = PronyArm { armE :: QNum, armTau :: QNum, armRate :: QNum } @-}
data PronyArm = PronyArm
  { armE    :: QNum
  , armTau  :: QNum
  , armRate :: QNum
  }

{-@ reflect allNonnegQ @-}
allNonnegQ :: [QNum] -> Bool
allNonnegQ []       = True
allNonnegQ (d : ds) = d >= ratQ 0 && allNonnegQ ds

{-@ reflect multiDissipationPowerQ @-}
multiDissipationPowerQ :: [QNum] -> QNum
multiDissipationPowerQ []       = ratQ 0
multiDissipationPowerQ (d : ds) = d + multiDissipationPowerQ ds

-- | Twin of multi_dissipation_nonneg: sum of non-negative per-channel powers is >= 0.
{-@ multiDissipationNonneg
      :: ds:{ [QNum] | allNonnegQ ds }
      -> { v:() | multiDissipationPowerQ ds >= 0 } @-}
multiDissipationNonneg :: [QNum] -> ()
multiDissipationNonneg []       = ()
multiDissipationNonneg (_ : ds) = multiDissipationNonneg ds

-- | Twin of inequality_secondLaw: passive inequality balance Delta psi + D <= 0 with D >= 0
-- and the mass condition implies transition admissibility.
{-@ inequalitySecondLaw
      :: d:{ QNum | d >= 0 }
      -> old:QState
      -> new:{ QState | massDensityQ old new && (qFreeEnergy new - qFreeEnergy old) + d <= 0 }
      -> { v:() | coreAdmissibleQ old new } @-}
inequalitySecondLaw :: QNum -> QState -> QState -> ()
inequalitySecondLaw _ _ _ = ()

-- | Twin of supplied_inequality_secondLaw: supplied power P covered by dissipation (P <= D)
-- with Delta psi + D <= P and the mass condition still descends.
{-@ suppliedInequalitySecondLaw
      :: d:QNum
      -> p:{ QNum | p <= d }
      -> old:QState
      -> new:{ QState | massDensityQ old new && (qFreeEnergy new - qFreeEnergy old) + d <= p }
      -> { v:() | coreAdmissibleQ old new } @-}
suppliedInequalitySecondLaw :: QNum -> QNum -> QState -> QState -> ()
suppliedInequalitySecondLaw _ _ _ _ = ()

-- | Twin of multi_secondLaw: finite convex channels under the passive inequality balance
-- satisfy the transition second law.
{-@ multiSecondLaw
      :: ds:{ [QNum] | allNonnegQ ds }
      -> old:QState
      -> new:{ QState | massDensityQ old new
                     && (qFreeEnergy new - qFreeEnergy old) + multiDissipationPowerQ ds <= 0 }
      -> { v:() | coreAdmissibleQ old new } @-}
multiSecondLaw :: [QNum] -> QState -> QState -> ()
multiSecondLaw ds _ _ = multiDissipationNonneg ds

{-@ reflect pronyArmPowerQ @-}
pronyArmPowerQ :: PronyArm -> QNum
pronyArmPowerQ a = armE a * armTau a * (armRate a * armRate a)

{-@ reflect pronyArmValidQ @-}
pronyArmValidQ :: PronyArm -> Bool
pronyArmValidQ a = armE a >= ratQ 0 && armTau a >= ratQ 0

{-@ reflect allPronyArmsValidQ @-}
allPronyArmsValidQ :: [PronyArm] -> Bool
allPronyArmsValidQ []       = True
allPronyArmsValidQ (a : as) = pronyArmValidQ a && allPronyArmsValidQ as

{-@ reflect pronyDissipationPowerQ @-}
pronyDissipationPowerQ :: [PronyArm] -> QNum
pronyDissipationPowerQ []       = ratQ 0
pronyDissipationPowerQ (a : as) = pronyArmPowerQ a + pronyDissipationPowerQ as

{-@ sqNonneg :: x:QNum -> { v:QNum | v == x * x && v >= 0 } @-}
sqNonneg :: QNum -> QNum
sqNonneg x = x * x

-- | Twin of prony_dissipationPower_eq: x * (E * tau * x) == E * tau * (x * x).
{-@ pronyDissipationPowerEq
      :: e:{ QNum | e >= 0 }
      -> tau:{ QNum | tau >= 0 }
      -> x:QNum
      -> { v:() | x * ((e * tau) * x) == e * tau * (x * x) } @-}
pronyDissipationPowerEq :: QNum -> QNum -> QNum -> ()
pronyDissipationPowerEq _ _ _ = ()

{-@ pronyArmPowerNonneg
      :: a:{ PronyArm | pronyArmValidQ a }
      -> { v:() | pronyArmPowerQ a >= 0 } @-}
pronyArmPowerNonneg :: PronyArm -> ()
pronyArmPowerNonneg a =
  let _ = sqNonneg (armRate a)
  in ()

-- | Twin of prony_dissipation_nonneg: sum_i E_i * tau_i * x_i^2 >= 0 for E_i >= 0, tau_i >= 0.
{-@ pronyDissipationNonneg
      :: arms:{ [PronyArm] | allPronyArmsValidQ arms }
      -> { v:() | pronyDissipationPowerQ arms >= 0 } @-}
pronyDissipationNonneg :: [PronyArm] -> ()
pronyDissipationNonneg []       = ()
pronyDissipationNonneg (a : as) =
  case pronyArmPowerNonneg a of
    () -> pronyDissipationNonneg as

-- | Twin of prony_secondLaw: viscoelastic step with Prony arms under the passive inequality
-- balance satisfies the transition second law.
{-@ pronySecondLaw
      :: arms:{ [PronyArm] | allPronyArmsValidQ arms }
      -> old:QState
      -> new:{ QState | massDensityQ old new
                     && (qFreeEnergy new - qFreeEnergy old) + pronyDissipationPowerQ arms <= 0 }
      -> { v:() | coreAdmissibleQ old new } @-}
pronySecondLaw :: [PronyArm] -> QState -> QState -> ()
pronySecondLaw arms _ _ = pronyDissipationNonneg arms
