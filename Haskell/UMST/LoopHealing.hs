-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- | UMST.LoopHealing (FORMAL-LOOP-HEALING-LAWS).
module UMST.LoopHealing
  ( healPreservesAdmittedHistory
  , healComposeMonotone
  , healLossRefused
  ) where

import UMST.CoreAdmissibleQ (QNum)

{-@ healPreservesAdmittedHistory
      :: admitted:QNum -> healed:{ QNum | 0 <= healed }
      -> { v:() | admitted <= admitted + healed } @-}
healPreservesAdmittedHistory :: QNum -> QNum -> ()
healPreservesAdmittedHistory _ _ = ()

{-@ healComposeMonotone
      :: admitted:QNum -> h1:{ QNum | 0 <= h1 } -> h2:{ QNum | 0 <= h2 }
      -> { v:() | admitted <= admitted + h1 && admitted + h1 <= admitted + h1 + h2 } @-}
healComposeMonotone :: QNum -> QNum -> QNum -> ()
healComposeMonotone _ _ _ = ()

{-@ healLossRefused
      :: before:QNum -> after:{ QNum | after < before }
      -> { v:() | not (before <= after) } @-}
healLossRefused :: QNum -> QNum -> ()
healLossRefused _ _ = ()
