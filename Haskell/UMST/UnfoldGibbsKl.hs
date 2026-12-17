-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | UMST.UnfoldGibbsKl (UNFOLD-GIBBS-KL-IDENTITY):
-- LiquidHaskell refinement twin of Lean/UnfoldGibbsKl.lean,
-- Coq/UnfoldGibbsKl.v, and Agda/UnfoldGibbsKl.agda.

module UMST.UnfoldGibbsKl
  ( freeEnergy
  , gibbsKlIdentity
  , gibbsKlNonnegIff
  , gibbsChannelFreeEnergyDescent
  , nonGibbsChannelRefused
  , equilibriumZeroKl
  ) where

import UMST.CoreAdmissibleQ (QNum)

{-@ reflect freeEnergy @-}
freeEnergy :: QNum -> QNum -> QNum -> QNum
freeEnergy kBT u h = u - kBT * h

{-@ gibbsKlIdentity
      :: kBT:{ QNum | kBT > 0 } -> f:QNum -> fEq:QNum
      -> { v:() | kBT * ((f - fEq) / kBT) == f - fEq } @-}
gibbsKlIdentity :: QNum -> QNum -> QNum -> ()
gibbsKlIdentity _ _ _ = ()

{-@ gibbsKlNonnegIff
      :: kBT:{ QNum | kBT > 0 } -> f:QNum -> fEq:QNum
      -> { v:() | (0 <= (f - fEq) / kBT) <=> (fEq <= f) } @-}
gibbsKlNonnegIff :: QNum -> QNum -> QNum -> ()
gibbsKlNonnegIff _ _ _ = ()

{-@ gibbsChannelFreeEnergyDescent
      :: kBT:{ QNum | kBT > 0 } -> fEq:QNum -> fBefore:QNum -> fAfter:QNum
      -> klBefore:QNum -> klAfter:{ QNum | klAfter <= klBefore }
      -> { _ : () | kBT * klBefore == fBefore - fEq && kBT * klAfter == fAfter - fEq }
      -> { v:() | fAfter <= fBefore } @-}
gibbsChannelFreeEnergyDescent :: QNum -> QNum -> QNum -> QNum -> QNum -> QNum -> () -> ()
gibbsChannelFreeEnergyDescent _ _ _ _ _ _ _ = ()

{-@ nonGibbsChannelRefused
      :: kBT:{ QNum | kBT > 0 } -> fEq:QNum -> fBefore:QNum -> fAfter:{ QNum | fBefore < fAfter }
      -> klBefore:QNum -> klAfter:QNum
      -> { _ : () | kBT * klBefore == fBefore - fEq && kBT * klAfter == fAfter - fEq }
      -> { v:() | not (klAfter <= klBefore) } @-}
nonGibbsChannelRefused :: QNum -> QNum -> QNum -> QNum -> QNum -> QNum -> () -> ()
nonGibbsChannelRefused _ _ _ _ _ _ _ = ()

{-@ equilibriumZeroKl
      :: kBT:{ QNum | kBT > 0 } -> fEq:QNum
      -> { v:() | (fEq - fEq) / kBT == 0 } @-}
equilibriumZeroKl :: QNum -> QNum -> ()
equilibriumZeroKl _ _ = ()
