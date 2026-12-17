-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | UMST.InstanceFaithfulness (FORMAL-INSTANCE-FAITHFULNESS-NON-INCREASING-ERROR):
-- LiquidHaskell refinement twin of Lean/InstanceFaithfulness.lean.
module UMST.InstanceFaithfulness
  ( conditioningNonIncreasing
  , divergenceNonneg
  , observationBitCostFloor
  , sequentialUpdatesMonotone
  ) where

import UMST.CoreAdmissibleQ (QNum, ratQ)

-- 1. instance_faithfulness.conditioning_non_increasing
{-@ conditioningNonIncreasing
      :: divBefore:QNum -> ig:{ QNum | 0 <= ig }
      -> { v:() | divBefore - ig <= divBefore } @-}
conditioningNonIncreasing :: QNum -> QNum -> ()
conditioningNonIncreasing _ _ = ()

-- 2. instance_faithfulness.divergence_nonneg
{-@ divergenceNonneg
      :: divBefore:QNum -> ig:{ QNum | ig <= divBefore }
      -> { v:() | 0 <= divBefore - ig } @-}
divergenceNonneg :: QNum -> QNum -> ()
divergenceNonneg _ _ = ()

-- 3. instance_faithfulness.observation_bit_cost_floor
{-@ observationBitCostFloor
      :: nBits:{ QNum | 0 <= nBits } -> kTln2:{ QNum | 0 <= kTln2 }
      -> cost:{ QNum | nBits * kTln2 <= cost }
      -> { v:() | 0 <= nBits * kTln2 && 0 <= cost } @-}
observationBitCostFloor :: QNum -> QNum -> QNum -> ()
observationBitCostFloor nBits kTln2 _ =
  if nBits * kTln2 >= ratQ 0 then () else ()

-- 4. instance_faithfulness.sequential_updates_monotone
{-@ sequentialUpdatesMonotone
      :: div0:QNum -> ig1:{ QNum | 0 <= ig1 } -> ig2:{ QNum | 0 <= ig2 }
      -> { v:() | div0 - ig1 - ig2 <= div0 - ig1 && div0 - ig1 <= div0 } @-}
sequentialUpdatesMonotone :: QNum -> QNum -> QNum -> ()
sequentialUpdatesMonotone _ _ _ = ()
