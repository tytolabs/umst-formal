-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- | UMST.Coordination.CoordinationSaving (FORMAL-COORDINATION-SAVING).
module UMST.Coordination.CoordinationSaving
  ( gluedErasureSavesMi
  , miBitsAllowanceNonneg
  , calibrationHumilityNonneg
  ) where

import UMST.CoreAdmissibleQ (QNum)

{-@ gluedErasureSavesMi
      :: kBT:{ QNum | 0 <= kBT } -> hA:QNum -> hB:QNum -> iAB:{ QNum | 0 <= iAB }
      -> { v:() | kBT * (hA + hB - iAB) <= kBT * (hA + hB) } @-}
gluedErasureSavesMi :: QNum -> QNum -> QNum -> QNum -> ()
gluedErasureSavesMi kBT _ _ iAB = if kBT * iAB >= 0 then () else ()

{-@ miBitsAllowanceNonneg
      :: kBT:{ QNum | 0 <= kBT } -> ln2:{ QNum | 0 <= ln2 } -> iBits:{ QNum | 0 <= iBits }
      -> { v:() | 0 <= kBT * ln2 * iBits } @-}
miBitsAllowanceNonneg :: QNum -> QNum -> QNum -> ()
miBitsAllowanceNonneg kBT ln2 _ = if kBT * ln2 >= 0 then () else ()

{-@ calibrationHumilityNonneg
      :: pHat:QNum -> pEmp:QNum
      -> { v:() | 0 <= (pHat - pEmp) * (pHat - pEmp) } @-}
calibrationHumilityNonneg :: QNum -> QNum -> ()
calibrationHumilityNonneg pHat pEmp = if pHat >= pEmp then () else ()
