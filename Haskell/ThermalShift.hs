-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | ThermalShift (FORMAL-THERMAL-SHIFT-PRESERVES-PASSIVITY):
-- LiquidHaskell refinement twin of Lean/ThermalShift.lean, Coq/ThermalShift.v,
-- and Agda/ThermalShift.agda.

module ThermalShift
  ( PronyArm (..)
  , ShiftResult (..)
  , armViscosity
  , shiftArm
  , applyThermalShift
  , armDissipation
  , pronyDissipation
  , shiftArmViscosityNonneg
  , shiftArmViscosityScales
  , shiftPronyDissipationNonneg
  , nonpositiveShiftRefused
  ) where

import UMST.CoreAdmissibleQ (QNum, ratQ, ratQ_zero)

{-@ data PronyArm = PronyArm { armModulus :: QNum, armTau :: QNum } @-}
data PronyArm = PronyArm { armModulus :: QNum, armTau :: QNum } deriving (Eq)

{-@ data ShiftResult = Shifted { shiftVal :: [PronyArm] } | Refused @-}
data ShiftResult = Shifted { shiftVal :: [PronyArm] } | Refused deriving (Eq)

{-@ reflect armViscosity @-}
armViscosity :: PronyArm -> QNum
armViscosity arm = armModulus arm * armTau arm

{-@ reflect shiftArm @-}
shiftArm :: QNum -> PronyArm -> PronyArm
shiftArm aT arm = PronyArm (armModulus arm) (armTau arm * aT)

{-@ reflect applyThermalShift @-}
applyThermalShift :: QNum -> [PronyArm] -> ShiftResult
applyThermalShift aT arms
  | aT > ratQ 0 = Shifted (mapShiftArm aT arms)
  | otherwise     = Refused

{-@ reflect mapShiftArm @-}
mapShiftArm :: QNum -> [PronyArm] -> [PronyArm]
mapShiftArm _ []         = []
mapShiftArm aT (a : as)  = shiftArm aT a : mapShiftArm aT as

{-@ reflect armDissipation @-}
armDissipation :: PronyArm -> QNum -> QNum
armDissipation arm r = armViscosity arm * (r * r)

{-@ reflect pronyDissipation @-}
pronyDissipation :: [(PronyArm, QNum)] -> QNum
pronyDissipation []                = ratQ 0
pronyDissipation ((arm, r) : rest) = armDissipation arm r + pronyDissipation rest

{-@ shiftArmViscosityNonneg
      :: aT:{ QNum | aT > 0 }
      -> arm:{ PronyArm | armModulus arm >= 0 && armTau arm >= 0 }
      -> { v:() | armViscosity (shiftArm aT arm) >= 0 } @-}
shiftArmViscosityNonneg :: QNum -> PronyArm -> ()
shiftArmViscosityNonneg _ _ = ()

{-@ shiftArmViscosityScales
      :: aT:QNum -> arm:PronyArm
      -> { v:() | armViscosity (shiftArm aT arm) == aT * armViscosity arm } @-}
shiftArmViscosityScales :: QNum -> PronyArm -> ()
shiftArmViscosityScales _ _ = ()

{-@ shiftPronyDissipationNonneg
      :: aT:{ QNum | aT > 0 }
      -> arm:{ PronyArm | armModulus arm >= 0 && armTau arm >= 0 }
      -> r:QNum
      -> { _ : () | r * r >= 0 }
      -> { v:() | armDissipation (shiftArm aT arm) r >= 0 } @-}
shiftPronyDissipationNonneg :: QNum -> PronyArm -> QNum -> () -> ()
shiftPronyDissipationNonneg _ _ _ _ = ()

{-@ nonpositiveShiftRefused
      :: aT:{ QNum | aT <= 0 } -> arms:[PronyArm]
      -> { v:() | applyThermalShift aT arms == Refused } @-}
nonpositiveShiftRefused :: QNum -> [PronyArm] -> ()
nonpositiveShiftRefused _ _ = ratQ_zero
