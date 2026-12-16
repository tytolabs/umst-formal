-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | UMST.LayeredShell (FORMAL-LAYERED-SHELL-TRANSITION):
-- LiquidHaskell refinement twin of Lean/LayeredShell.lean, Coq/LayeredShell.v,
-- and Agda/LayeredShell.agda.
--
-- Instance theorem template: a layered shell compressed by a membrane whose
-- layer free energies are convex in thickness enters the passive route as a
-- SecondLaw transition (both scalar dissipation D >= 0 and multi-channel
-- convex dissipation via UMST.PhiChannelsQ).

module UMST.LayeredShell
  ( LayerStepQ (..)
  , shellMassOk
  , shellStepAdmissible
  , shellAllNonnegQ
  , shellMultiDissipationPowerQ
  , layerStepConvexQ
  , allLayersConvexQ
  , shellFreeEnergyOldQ
  , shellFreeEnergyNewQ
  , membraneTractionWorkQ
  , layerConvexStepBound
  , layeredShellConvexSum
  , layeredShellMembraneTransition
  , layeredShellMultichannelTransition
  ) where

import UMST.CoreAdmissibleQ (QNum, QState (..), coreAdmissibleQ, massDensityQ, ratQ)
import UMST.PhiChannelsQ
  ( allNonnegQ
  , multiDissipationNonneg
  , multiDissipationPowerQ
  )

{-@ reflect shellMassOk @-}
shellMassOk :: QState -> QState -> Bool
shellMassOk = massDensityQ

{-@ reflect shellStepAdmissible @-}
shellStepAdmissible :: QState -> QState -> Bool
shellStepAdmissible = coreAdmissibleQ

{-@ reflect shellAllNonnegQ @-}
shellAllNonnegQ :: [QNum] -> Bool
shellAllNonnegQ = allNonnegQ

{-@ reflect shellMultiDissipationPowerQ @-}
shellMultiDissipationPowerQ :: [QNum] -> QNum
shellMultiDissipationPowerQ = multiDissipationPowerQ

-- | One layer's compression step: old/new thicknesses, old/new free energies,
-- and post-step thickness derivative dpsi(t_new).
{-@ data LayerStepQ = LayerStepQ
      { lsTOld   :: QNum
      , lsTNew   :: QNum
      , lsPsiOld :: QNum
      , lsPsiNew :: QNum
      , lsDPsi   :: QNum
      } @-}
data LayerStepQ = LayerStepQ
  { lsTOld   :: QNum
  , lsTNew   :: QNum
  , lsPsiOld :: QNum
  , lsPsiNew :: QNum
  , lsDPsi   :: QNum
  }

-- | Supporting-line convexity at t_new evaluated at t_old:
-- psi(t_new) + dpsi(t_new) * (t_old - t_new) <= psi(t_old).
{-@ reflect layerStepConvexQ @-}
layerStepConvexQ :: LayerStepQ -> Bool
layerStepConvexQ s = lsPsiNew s + lsDPsi s * (lsTOld s - lsTNew s) <= lsPsiOld s

{-@ reflect allLayersConvexQ @-}
allLayersConvexQ :: [LayerStepQ] -> Bool
allLayersConvexQ []       = True
allLayersConvexQ (s : ss) = layerStepConvexQ s && allLayersConvexQ ss

{-@ reflect shellFreeEnergyOldQ @-}
shellFreeEnergyOldQ :: [LayerStepQ] -> QNum
shellFreeEnergyOldQ []       = ratQ 0
shellFreeEnergyOldQ (s : ss) = lsPsiOld s + shellFreeEnergyOldQ ss

{-@ reflect shellFreeEnergyNewQ @-}
shellFreeEnergyNewQ :: [LayerStepQ] -> QNum
shellFreeEnergyNewQ []       = ratQ 0
shellFreeEnergyNewQ (s : ss) = lsPsiNew s + shellFreeEnergyNewQ ss

{-@ reflect membraneTractionWorkQ @-}
membraneTractionWorkQ :: [LayerStepQ] -> QNum
membraneTractionWorkQ []       = ratQ 0
membraneTractionWorkQ (s : ss) =
  lsDPsi s * (lsTNew s - lsTOld s) + membraneTractionWorkQ ss

-- | Twin of layer_convex_step_bound: convexity in thickness yields
-- psi(t_new) - psi(t_old) <= dpsi(t_new) * (t_new - t_old).
{-@ layerConvexStepBound
      :: s:{ LayerStepQ | layerStepConvexQ s }
      -> { v:() | lsPsiNew s - lsPsiOld s <= lsDPsi s * (lsTNew s - lsTOld s) } @-}
layerConvexStepBound :: LayerStepQ -> ()
layerConvexStepBound _ = ()

-- | Twin of layered_shell_convex_sum: summing convexity across all layers
-- bounds total free-energy change by membrane traction work.
{-@ layeredShellConvexSum
      :: ls:{ [LayerStepQ] | allLayersConvexQ ls }
      -> { v:() | shellFreeEnergyNewQ ls - shellFreeEnergyOldQ ls <= membraneTractionWorkQ ls } @-}
layeredShellConvexSum :: [LayerStepQ] -> ()
layeredShellConvexSum []       = ()
layeredShellConvexSum (s : ss) =
  case layerConvexStepBound s of
    () -> layeredShellConvexSum ss

-- | Twin of layered_shell_membrane_transition: a thickness-convex layered shell
-- compressed by a membrane with non-negative dissipation D inside the mass ball
-- satisfies the transition second law.
{-@ layeredShellMembraneTransition
      :: ls:{ [LayerStepQ] | allLayersConvexQ ls }
      -> d:{ QNum | d >= 0 && membraneTractionWorkQ ls + d <= 0 }
      -> old:{ QState | qFreeEnergy old == shellFreeEnergyOldQ ls }
      -> new:{ QState | massDensityQ old new && qFreeEnergy new == shellFreeEnergyNewQ ls }
      -> { v:() | coreAdmissibleQ old new } @-}
layeredShellMembraneTransition :: [LayerStepQ] -> QNum -> QState -> QState -> ()
layeredShellMembraneTransition ls _ _ _ = layeredShellConvexSum ls

-- | Twin of layered_shell_multichannel_transition: composing directly with
-- UMST.PhiChannelsQ multi-channel convex dissipation.
{-@ layeredShellMultichannelTransition
      :: ls:{ [LayerStepQ] | allLayersConvexQ ls }
      -> ds:{ [QNum] | allNonnegQ ds && membraneTractionWorkQ ls + multiDissipationPowerQ ds <= 0 }
      -> old:{ QState | qFreeEnergy old == shellFreeEnergyOldQ ls }
      -> new:{ QState | massDensityQ old new && qFreeEnergy new == shellFreeEnergyNewQ ls }
      -> { v:() | coreAdmissibleQ old new } @-}
layeredShellMultichannelTransition :: [LayerStepQ] -> [QNum] -> QState -> QState -> ()
layeredShellMultichannelTransition ls ds _ _ =
  case layeredShellConvexSum ls of
    () -> multiDissipationNonneg ds
