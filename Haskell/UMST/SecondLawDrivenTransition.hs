-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- | UMST.SecondLawDrivenTransition (FORMAL-SECONDLAW-DRIVEN-TRANSITION).
module UMST.SecondLawDrivenTransition
  ( drivenStepAdmissible
  , drivenStepPassiveSpecialization
  , drivenStepViolationRefused
  ) where

import UMST.CoreAdmissibleQ (QNum)

{-@ drivenStepAdmissible
      :: dF:QNum -> wIn:QNum -> kBTI:QNum
      -> { v:() | (dF <= wIn + kBTI) <=> (dF - wIn - kBTI <= 0) } @-}
drivenStepAdmissible :: QNum -> QNum -> QNum -> ()
drivenStepAdmissible _ _ _ = ()

{-@ drivenStepPassiveSpecialization
      :: dF:{ QNum | dF <= 0 + 0 }
      -> { v:() | dF <= 0 } @-}
drivenStepPassiveSpecialization :: QNum -> ()
drivenStepPassiveSpecialization _ = ()

{-@ drivenStepViolationRefused
      :: dF:QNum -> wIn:QNum -> kBTI:{ QNum | wIn + kBTI < dF }
      -> { v:() | not (dF <= wIn + kBTI) } @-}
drivenStepViolationRefused :: QNum -> QNum -> QNum -> ()
drivenStepViolationRefused _ _ _ = ()
