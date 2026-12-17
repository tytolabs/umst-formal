-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | UMST.StorageReclaim (P81g — Autonomous Hardware-Agnostic HAL Storage Reclaim):
-- LiquidHaskell refinement twin of Lean/StorageReclaim.lean, Coq/StorageReclaim.v,
-- and Agda/StorageReclaim.agda.
module UMST.StorageReclaim
  ( StorageState (..)
  , minBarrier
  , reclaimEphemeral
  , storageCbfBarrier
  , reclaimPreservesLiveWork
  , reclaimRestoresCbfBarrier
  , reclaimSecondLawMonotone
  ) where

import UMST.CoreAdmissibleQ (QNum)
import UMST.BarrierSubcycle (minBarrier)

{-@ data StorageState = StorageState
      { liveBytes      :: QNum
      , ephemeralBytes :: QNum
      } @-}
data StorageState = StorageState
  { liveBytes      :: QNum
  , ephemeralBytes :: QNum
  } deriving (Eq)

{-@ reflect reclaimEphemeral @-}
reclaimEphemeral :: StorageState -> QNum -> StorageState
reclaimEphemeral (StorageState l e) r = StorageState l (e - r)

{-@ reflect storageCbfBarrier @-}
storageCbfBarrier :: QNum -> QNum -> QNum -> QNum -> QNum
storageCbfBarrier free fl tMax tDisk = minBarrier (free - fl) (tMax - tDisk)

{-@ reclaimPreservesLiveWork
      :: s:StorageState
      -> reclaimed:{ QNum | 0 <= reclaimed && reclaimed <= ephemeralBytes s }
      -> { v:() | liveBytes (reclaimEphemeral s reclaimed) == liveBytes s
                  && liveBytes s <= liveBytes (reclaimEphemeral s reclaimed) } @-}
reclaimPreservesLiveWork :: StorageState -> QNum -> ()
reclaimPreservesLiveWork (StorageState _ _) _ = ()

{-@ reclaimRestoresCbfBarrier
      :: free:QNum -> fl:QNum -> tMax:QNum -> tDisk:QNum
      -> margin:{ QNum | storageCbfBarrier free fl tMax tDisk < margin }
      -> reclaimed:{ QNum | 0 < reclaimed }
      -> thermalGain:{ QNum | 0 < thermalGain }
      -> { v:() | storageCbfBarrier free fl tMax tDisk
                  < storageCbfBarrier (free + reclaimed) fl tMax (tDisk - thermalGain) } @-}
reclaimRestoresCbfBarrier :: QNum -> QNum -> QNum -> QNum -> QNum -> QNum -> QNum -> ()
reclaimRestoresCbfBarrier free fl tMax tDisk _ reclaimed thermalGain =
  if free - fl <= tMax - tDisk
  then (if free + reclaimed - fl <= tMax - (tDisk - thermalGain) then () else ())
  else (if free + reclaimed - fl <= tMax - (tDisk - thermalGain) then () else ())

{-@ reclaimSecondLawMonotone
      :: dRebuild:QNum -> dSavedStall:QNum
      -> { v:() | ((dRebuild <= dSavedStall) <=> (dRebuild - dSavedStall <= 0))
                  && (dSavedStall < dRebuild => not (dRebuild <= dSavedStall)) } @-}
reclaimSecondLawMonotone :: QNum -> QNum -> ()
reclaimSecondLawMonotone _ _ = ()
