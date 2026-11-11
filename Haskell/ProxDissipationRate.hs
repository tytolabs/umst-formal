-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- Twin of Lean/UnfoldProxStepLaws.lean prox_dissipation_rate_nonneg, Coq/UnfoldProxStepLaws.v and
-- Agda/UnfoldProxStepLaws.agda over the rationals, as a LiquidHaskell proof (checked when the cabal library
-- liquid-twins builds): for a dissipation potential phi with phi 0 = 0 and phi v >= 0, the subgradient inequality
-- phi 0 >= phi v + b (0 - v) at the prox step's rate v gives phi v <= b v, so the dissipation rate b v is
-- nonnegative.
module ProxDissipationRate
  ( prox_dissipation_rate_nonneg
  ) where

import Data.Ratio (Ratio)

{-@ embed Ratio * as real @-}

{-@ prox_dissipation_rate_nonneg :: phi:(Rational -> Rational) -> v:Rational -> b:Rational
      -> { phi 0 == 0 && 0 <= phi v && phi 0 >= phi v + b * (0 - v) => phi v <= b * v && 0 <= b * v } @-}
prox_dissipation_rate_nonneg :: (Ratio Integer -> Ratio Integer) -> Ratio Integer -> Ratio Integer -> ()
prox_dissipation_rate_nonneg _ _ _ = ()
