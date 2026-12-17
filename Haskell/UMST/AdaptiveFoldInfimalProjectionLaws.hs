-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | UMST.AdaptiveFoldInfimalProjectionLaws (FOLD-INFIMAL-PROJECTION-LAWS):
-- LiquidHaskell refinement twin of Lean/AdaptiveFoldInfimalProjectionLaws.lean,
-- Coq/AdaptiveFoldInfimalProjectionLaws.v, and Agda twin.

module UMST.AdaptiveFoldInfimalProjectionLaws
  ( infimalProjectionZero
  , infimalProjectionConvex
  , cochainCommutesHangingFaceFlux
  , nonCommutingRestrictionRefused
  ) where

import UMST.CoreAdmissibleQ (QNum)

{-@ infimalProjectionZero
      :: phi00:{ QNum | phi00 == 0 }
      -> phiBar0:{ QNum | 0 <= phiBar0 && phiBar0 <= phi00 }
      -> { v:() | phiBar0 == 0 } @-}
infimalProjectionZero :: QNum -> QNum -> ()
infimalProjectionZero _ _ = ()

{-@ infimalProjectionConvex
      :: t:{ QNum | 0 <= t && t <= 1 }
      -> pBarMid:QNum -> pMid:QNum
      -> pBar1:QNum -> pBar2:QNum -> p1:QNum -> p2:QNum
      -> { _ : () | pBarMid <= pMid
                 && pMid <= (1 - t) * p1 + t * p2
                 && pBar1 == p1 && pBar2 == p2 }
      -> { v:() | pBarMid <= (1 - t) * pBar1 + t * pBar2 } @-}
infimalProjectionConvex :: QNum -> QNum -> QNum -> QNum -> QNum -> QNum -> QNum -> () -> ()
infimalProjectionConvex _ _ _ _ _ _ _ _ = ()

{-@ cochainCommutesHangingFaceFlux
      :: rDelta:QNum -> deltaR:{ QNum | rDelta == deltaR }
      -> f1:QNum -> f2:{ QNum | deltaR == f1 + f2 }
      -> { v:() | rDelta == f1 + f2 } @-}
cochainCommutesHangingFaceFlux :: QNum -> QNum -> QNum -> QNum -> ()
cochainCommutesHangingFaceFlux _ _ _ _ = ()

{-@ nonCommutingRestrictionRefused
      :: rDelta:QNum -> deltaR:{ QNum | rDelta - deltaR /= 0 }
      -> { v:() | not (rDelta == deltaR) } @-}
nonCommutingRestrictionRefused :: QNum -> QNum -> ()
nonCommutingRestrictionRefused _ _ = ()
