-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- | UMST.DEC (FORMAL-DEC-GENERAL-COMPLEX, Statement F2).
module UMST.DEC
  ( decDdZeroTriangle
  , decAdjointIdentity
  , decClosedConservation
  ) where

import UMST.CoreAdmissibleQ (QNum)

{-@ decDdZeroTriangle
      :: x0:QNum -> x1:QNum -> x2:QNum
      -> { v:() | (x1 - x0) + (x2 - x1) - (x2 - x0) == 0 } @-}
decDdZeroTriangle :: QNum -> QNum -> QNum -> ()
decDdZeroTriangle _ _ _ = ()

{-@ decAdjointIdentity
      :: x0:QNum -> x1:QNum -> x2:QNum -> j01:QNum -> j12:QNum -> j02:QNum
      -> { v:() | (x1 - x0) * j01 + (x2 - x1) * j12 + (x2 - x0) * j02
                  == x0 * (0 - j01 - j02) + x1 * (j01 - j12) + x2 * (j12 + j02) } @-}
decAdjointIdentity :: QNum -> QNum -> QNum -> QNum -> QNum -> QNum -> ()
decAdjointIdentity _ _ _ _ _ _ = ()

{-@ decClosedConservation
      :: j01:QNum -> j12:QNum -> j02:QNum
      -> { v:() | (0 - j01 - j02) + (j01 - j12) + (j12 + j02) == 0 } @-}
decClosedConservation :: QNum -> QNum -> QNum -> ()
decClosedConservation _ _ _ = ()
