-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- | UMST.DevelopmentLyapunov (FORMAL-DEVELOPMENT-LYAPUNOV).
module UMST.DevelopmentLyapunov
  ( devV
  , devLyapunovNonneg
  , devLyapunovStepNonincreasing
  , devLyapunovRegressionRefused
  ) where

import UMST.CoreAdmissibleQ (QNum)

{-@ reflect devV @-}
devV :: QNum -> QNum -> QNum -> QNum -> QNum
devV wD d u h = wD * d + u + h

{-@ devLyapunovNonneg
      :: wD:{ QNum | 0 <= wD } -> d:{ QNum | 0 <= d }
      -> u:{ QNum | 0 <= u } -> h:{ QNum | 0 <= h }
      -> { v:() | 0 <= devV wD d u h } @-}
devLyapunovNonneg :: QNum -> QNum -> QNum -> QNum -> ()
devLyapunovNonneg _ _ _ _ = ()

{-@ devLyapunovStepNonincreasing
      :: wD:{ QNum | 0 <= wD } -> d0:QNum -> d1:{ QNum | d1 <= d0 }
      -> u0:QNum -> u1:{ QNum | u1 <= u0 } -> h0:QNum -> h1:{ QNum | h1 <= h0 }
      -> { v:() | devV wD d1 u1 h1 <= devV wD d0 u0 h0 } @-}
devLyapunovStepNonincreasing :: QNum -> QNum -> QNum -> QNum -> QNum -> QNum -> QNum -> ()
devLyapunovStepNonincreasing _ _ _ _ _ _ _ = ()

{-@ devLyapunovRegressionRefused
      :: v0:QNum -> v1:{ QNum | v0 < v1 }
      -> { v:() | not (v1 <= v0) } @-}
devLyapunovRegressionRefused :: QNum -> QNum -> ()
devLyapunovRegressionRefused _ _ = ()
