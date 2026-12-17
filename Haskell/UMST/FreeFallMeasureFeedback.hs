-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | UMST.FreeFallMeasureFeedback (MEASUREMENT-COST-PER-BIT):
-- LiquidHaskell refinement twin of Lean/FreeFall.lean::freeFall_measurement_cost_per_bit,
-- Coq/FreeFall.v, and Agda/FreeFall.agda.
module UMST.FreeFallMeasureFeedback
  ( freeFallMeasurementCostPerBit
  ) where

import UMST.CoreAdmissibleQ (QNum)

{-@ freeFallMeasurementCostPerBit
      :: e:{ QNum | 0 <= e && e <= 1 }
      -> kT:{ QNum | 0 <= kT }
      -> ln2:{ QNum | 0 <= ln2 }
      -> bits:{ QNum | 0 <= bits }
      -> wMeas:{ QNum | kT * ln2 * bits <= wMeas }
      -> { v:() | e * e <= 1 && 0 <= kT * ln2 * bits && kT * ln2 * bits <= wMeas } @-}
freeFallMeasurementCostPerBit :: QNum -> QNum -> QNum -> QNum -> QNum -> ()
freeFallMeasurementCostPerBit e kT ln2 _ _ =
  if e * e <= 1 && kT * ln2 >= 0 then () else ()
