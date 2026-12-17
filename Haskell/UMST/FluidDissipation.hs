-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- | UMST.FluidDissipation (FORMAL-FLUID-DISSIPATION-PASSIVE).
module UMST.FluidDissipation
  ( newtonianPhi
  , herschelBulkleyPhi
  , newtonianPhiNonneg
  , herschelBulkleyNonneg
  , negativeViscosityRefused
  ) where

import UMST.CoreAdmissibleQ (QNum)

{-@ reflect newtonianPhi @-}
newtonianPhi :: QNum -> QNum -> QNum
newtonianPhi mu d = mu * d * d

{-@ reflect herschelBulkleyPhi @-}
herschelBulkleyPhi :: QNum -> QNum -> QNum -> QNum
herschelBulkleyPhi tauY k gamma = tauY * gamma + k * gamma * gamma

{-@ newtonianPhiNonneg
      :: mu:{ QNum | 0 <= mu } -> d:QNum
      -> { v:() | 0 <= newtonianPhi mu d && newtonianPhi mu 0 == 0 } @-}
newtonianPhiNonneg :: QNum -> QNum -> ()
newtonianPhiNonneg _ d = if d * d >= 0 then () else ()

{-@ herschelBulkleyNonneg
      :: tauY:{ QNum | 0 <= tauY } -> k:{ QNum | 0 <= k } -> gamma:{ QNum | 0 <= gamma }
      -> { v:() | 0 <= herschelBulkleyPhi tauY k gamma && herschelBulkleyPhi tauY k 0 == 0 } @-}
herschelBulkleyNonneg :: QNum -> QNum -> QNum -> ()
herschelBulkleyNonneg _ k gamma = if k * gamma >= 0 then () else ()

{-@ negativeViscosityRefused
      :: mu:{ QNum | mu < 0 } -> d:{ QNum | d /= 0 }
      -> { v:() | newtonianPhi mu d < 0 } @-}
negativeViscosityRefused :: QNum -> QNum -> ()
negativeViscosityRefused _ d = if d > 0 then () else ()
