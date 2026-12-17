-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- | UMST.QuadraticDrag (FORMAL-FLIGHT-ENERGY-NONINCREASING).
module UMST.QuadraticDrag
  ( dragPower
  , quadraticDragPowerNonneg
  , flightEnergyNonincreasing
  , negativeDragRefused
  ) where

import UMST.CoreAdmissibleQ (QNum)

{-@ reflect dragPower @-}
dragPower :: QNum -> QNum -> QNum
dragPower cD v = cD * v * v * v

{-@ quadraticDragPowerNonneg
      :: cD:{ QNum | 0 <= cD } -> v:{ QNum | 0 <= v }
      -> { v0:() | 0 <= dragPower cD v } @-}
quadraticDragPowerNonneg :: QNum -> QNum -> ()
quadraticDragPowerNonneg cD v =
  if cD * v >= 0 && v * v >= 0 then () else ()

{-@ flightEnergyNonincreasing
      :: e0:QNum -> dt:{ QNum | 0 <= dt } -> cD:{ QNum | 0 <= cD } -> v:{ QNum | 0 <= v }
      -> { v0:() | e0 - dt * dragPower cD v <= e0 } @-}
flightEnergyNonincreasing :: QNum -> QNum -> QNum -> QNum -> ()
flightEnergyNonincreasing _ _ cD v =
  if cD * v >= 0 && v * v >= 0 && dragPower cD v >= 0 then () else ()

{-@ negativeDragRefused
      :: cD:{ QNum | cD < 0 } -> v:{ QNum | 0 < v }
      -> { v0:() | dragPower cD v < 0 } @-}
negativeDragRefused :: QNum -> QNum -> ()
negativeDragRefused cD v =
  if cD * v < 0 && v * v > 0 then () else ()
