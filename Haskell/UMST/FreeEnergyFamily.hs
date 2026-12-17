-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | UMST.FreeEnergyFamily (FORMAL-FREE-ENERGY-FAMILY-THERMODYNAMIC-LIMIT):
-- LiquidHaskell refinement twin of Lean/FreeEnergyFamily.lean.
module UMST.FreeEnergyFamily
  ( orderingMinOneMax
  , monotoneUnderThermalOp
  , additiveOnProducts
  , extractableWorkBound
  , formationWorkBound
  , iidCollapsePerCopy
  ) where

import UMST.CoreAdmissibleQ (QNum)

-- 1. free_energy_family.ordering_min_one_max
{-@ orderingMinOneMax
      :: fMin:QNum -> fOne:{ QNum | fMin <= fOne } -> fMax:{ QNum | fOne <= fMax }
      -> { v:() | fMin <= fOne && fOne <= fMax && fMin <= fMax } @-}
orderingMinOneMax :: QNum -> QNum -> QNum -> ()
orderingMinOneMax _ _ _ = ()

-- 2. free_energy_family.monotone_under_thermal_op
{-@ monotoneUnderThermalOp
      :: fAlpha:QNum -> d:{ QNum | 0 <= d }
      -> { v:() | fAlpha - d <= fAlpha } @-}
monotoneUnderThermalOp :: QNum -> QNum -> ()
monotoneUnderThermalOp _ _ = ()

-- 3. free_energy_family.additive_on_products
{-@ additiveOnProducts
      :: fp:QNum -> fq:QNum -> eqp:QNum -> eqq:QNum
      -> { v:() | (fp + fq) - (eqp + eqq) == (fp - eqp) + (fq - eqq) } @-}
additiveOnProducts :: QNum -> QNum -> QNum -> QNum -> ()
additiveOnProducts _ _ _ _ = ()

-- 4. free_energy_family.extractable_work_bound
{-@ extractableWorkBound
      :: fEq:QNum -> fMin:QNum -> fOne:{ QNum | fMin <= fOne }
      -> wExt:{ QNum | wExt <= fMin - fEq }
      -> { v:() | wExt <= fMin - fEq && wExt <= fOne - fEq } @-}
extractableWorkBound :: QNum -> QNum -> QNum -> QNum -> ()
extractableWorkBound _ _ _ _ = ()

-- 5. free_energy_family.formation_work_bound
{-@ formationWorkBound
      :: fEq:QNum -> fMin:QNum -> fOne:{ QNum | fMin <= fOne } -> fMax:{ QNum | fOne <= fMax }
      -> wExt:{ QNum | wExt <= fMin - fEq }
      -> wForm:{ QNum | fMax - fEq <= wForm }
      -> { v:() | fOne - fEq <= wForm && wExt <= wForm } @-}
formationWorkBound :: QNum -> QNum -> QNum -> QNum -> QNum -> QNum -> ()
formationWorkBound _ _ _ _ _ _ = ()

-- 6. free_energy_family.iid_collapse_per_copy
{-@ iidCollapsePerCopy
      :: n:QNum -> invN:{ QNum | n * invN == 1 } -> fOne:QNum
      -> { v:() | (n * fOne) * invN == fOne } @-}
iidCollapsePerCopy :: QNum -> QNum -> QNum -> ()
iidCollapsePerCopy _ _ _ = ()
