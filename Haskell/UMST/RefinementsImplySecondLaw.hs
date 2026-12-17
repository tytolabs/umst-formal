-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- | UMST.RefinementsImplySecondLaw (FORMAL-REFINEMENTS-IMPLY-SECONDLAW).
module UMST.RefinementsImplySecondLaw
  ( fAlphaOne
  , genericDegeneracyImpliesSecondLaw
  , fAlphaOneImpliesSecondLaw
  , housekeepingExcessImpliesSecondLaw
  ) where

import UMST.CoreAdmissibleQ (QNum)

{-@ reflect fAlphaOne @-}
fAlphaOne :: QNum -> QNum -> QNum -> QNum
fAlphaOne u temp s = u - temp * s

{-@ genericDegeneracyImpliesSecondLaw
      :: dE:{ QNum | dE == 0 } -> dS:{ QNum | 0 <= dS } -> temp:{ QNum | 0 <= temp }
      -> { v:() | dE - temp * dS <= 0 } @-}
genericDegeneracyImpliesSecondLaw :: QNum -> QNum -> QNum -> ()
genericDegeneracyImpliesSecondLaw _ _ _ = ()

{-@ fAlphaOneImpliesSecondLaw
      :: u0:QNum -> u1:QNum -> s0:QNum -> s1:QNum -> temp:QNum
      -> wIn:{ QNum | fAlphaOne u1 temp s1 - fAlphaOne u0 temp s0 <= wIn }
      -> { v:() | (u1 - temp * s1) - (u0 - temp * s0) <= wIn } @-}
fAlphaOneImpliesSecondLaw :: QNum -> QNum -> QNum -> QNum -> QNum -> QNum -> ()
fAlphaOneImpliesSecondLaw _ _ _ _ _ _ = ()

{-@ housekeepingExcessImpliesSecondLaw
      :: sHk:{ QNum | 0 <= sHk } -> sEx:{ QNum | 0 <= sEx } -> temp:{ QNum | 0 <= temp }
      -> wIn:QNum -> dF:{ QNum | dF == wIn - temp * (sHk + sEx) }
      -> { v:() | 0 <= sHk + sEx && dF <= wIn } @-}
housekeepingExcessImpliesSecondLaw :: QNum -> QNum -> QNum -> QNum -> QNum -> ()
housekeepingExcessImpliesSecondLaw sHk sEx temp _ _ =
  if temp * (sHk + sEx) >= 0 then () else ()
