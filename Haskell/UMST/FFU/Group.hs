-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | UMST.FFU.Group (FFU-L2-GROUP-LEAN):
-- LiquidHaskell refinement twin of Lean/FFU/Group.lean, Coq/FFU/Group.v,
-- and Agda/FFU/Group.agda, composing UMST.FFU.Unit and
-- Coordination.CooperationSaving.

module UMST.FFU.Group
  ( UnitGroup (..)
  , consUnit
  , allUnitsAdmissible
  , groupAdmissible
  , groupAdmissibleOfMembers
  , groupEmptyMemberInadmissible
  , groupCoordinationSavingFromErase
  , groupCoordinationSavingSecondLaw
  , elemSpine
  , nonEmptyList
  , mi
  , minQ
  , separateFloor
  , gluedFloor
  , savingFloor
  ) where

import UMST.FFU.Unit
  ( FrugalUnit (..)
  , SpineId (..)
  , admissibleUnit
  , elemSpine
  , nonEmptyList
  , empty_return_inadmissible
  )
import Coordination.CooperationSaving
  ( mi
  , minQ
  , separateFloor
  , gluedFloor
  , savingFloor
  , glued_floor_saving
  , coordinationSaving_secondLaw
  )

{-@ data UnitGroup s = UnitGroup { groupMembers :: [FrugalUnit s] } @-}
data UnitGroup s = UnitGroup { groupMembers :: [FrugalUnit s] }

{-@ reflect allUnitsAdmissible @-}
allUnitsAdmissible :: [FrugalUnit s] -> Bool
allUnitsAdmissible []       = True
allUnitsAdmissible (u : us) = admissibleUnit u && allUnitsAdmissible us

{-@ reflect groupAdmissible @-}
groupAdmissible :: UnitGroup s -> Bool
groupAdmissible g = allUnitsAdmissible (groupMembers g)

{-@ groupAdmissibleOfMembers
      :: g:UnitGroup s
      -> { v:() | groupAdmissible g <=> allUnitsAdmissible (groupMembers g) } @-}
groupAdmissibleOfMembers :: UnitGroup s -> ()
groupAdmissibleOfMembers _ = ()

{-@ groupEmptyMemberInadmissible
      :: u:FrugalUnit s -> us:[FrugalUnit s]
      -> sId:{ SpineId | elemSpine sId (unitConsumed u) && not (nonEmptyList (unitReturn u sId)) }
      -> { v:() | not (admissibleUnit u) && not (groupAdmissible (UnitGroup (consUnit u us))) } @-}
groupEmptyMemberInadmissible :: FrugalUnit s -> [FrugalUnit s] -> SpineId -> ()
groupEmptyMemberInadmissible u _ sId = empty_return_inadmissible u sId

{-@ reflect consUnit @-}
consUnit :: FrugalUnit s -> [FrugalUnit s] -> [FrugalUnit s]
consUnit u us = u : us

{-@ groupCoordinationSavingFromErase
      :: kBT:{ Rational | kBT >= 0 }
      -> hA:Rational -> hB:Rational
      -> hAB:{ Rational | mi hA hB hAB >= 0 && mi hA hB hAB <= hA && mi hA hB hAB <= hB }
      -> { v:() | gluedFloor kBT hAB == separateFloor kBT hA hB - savingFloor kBT hA hB hAB
               && savingFloor kBT hA hB hAB >= 0
               && savingFloor kBT hA hB hAB <= kBT * minQ hA hB } @-}
groupCoordinationSavingFromErase :: Rational -> Rational -> Rational -> Rational -> ()
groupCoordinationSavingFromErase = glued_floor_saving

{-@ groupCoordinationSavingSecondLaw
      :: kBT:Rational -> wA:Rational -> wB:Rational -> wAB:Rational
      -> hA:{ Rational | kBT * hA <= wA }
      -> hB:{ Rational | kBT * hB <= wB }
      -> hAB:{ Rational | kBT * hAB <= wAB }
      -> { v:() | wA - kBT * hA >= 0
               && wB - kBT * hB >= 0
               && wA + wB - wAB <= (wA - kBT * hA) + (wB - kBT * hB) + savingFloor kBT hA hB hAB } @-}
groupCoordinationSavingSecondLaw
  :: Rational -> Rational -> Rational -> Rational -> Rational -> Rational -> Rational -> ()
groupCoordinationSavingSecondLaw = coordinationSaving_secondLaw
