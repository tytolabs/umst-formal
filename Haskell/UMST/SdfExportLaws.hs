-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | UMST.SdfExportLaws (FORMAL-SDF-EXPORT-ZERO-SET-BOUND-AND-FORGETFUL-FUNCTOR):
-- LiquidHaskell refinement twin of Lean/SdfExportLaws.lean across laws F1, F2, F4.
module UMST.SdfExportLaws
  ( minSdf
  , maxSdf
  , zeroSetInclusion
  , zeroSetHausdorffBound
  , forgetfulZeroErasure
  , omittedBitCountAdditive
  , rationalGridLcmExact
  , toleranceEnclosureMonotone
  ) where

import UMST.CoreAdmissibleQ (QNum, ratQ)

{-@ reflect minSdf @-}
minSdf :: QNum -> QNum -> QNum
minSdf a b = if a <= b then a else b

{-@ reflect maxSdf @-}
maxSdf :: QNum -> QNum -> QNum
maxSdf a b = if a >= b then a else b

-- 1. sdf_export.zero_set_inclusion
{-@ zeroSetInclusion
      :: m:QNum -> invM:{ QNum | 0 <= invM && m * invM == 1 }
      -> d:QNum -> absF:{ QNum | m * d <= absF }
      -> eps:{ QNum | absF <= eps }
      -> { v:() | d <= eps * invM } @-}
zeroSetInclusion :: QNum -> QNum -> QNum -> QNum -> QNum -> ()
zeroSetInclusion m invM d _ eps =
  if (eps - m * d) * invM >= ratQ 0 then () else ()

-- 2. sdf_export.zero_set_hausdorff_bound
{-@ zeroSetHausdorffBound
      :: m:QNum -> m':QNum
      -> d1:{ QNum | 0 <= d1 } -> d2:{ QNum | 0 <= d2 }
      -> eps:{ QNum | m * d1 <= eps && m' * d2 <= eps }
      -> { v:() | minSdf m m' * maxSdf d1 d2 <= eps } @-}
zeroSetHausdorffBound :: QNum -> QNum -> QNum -> QNum -> QNum -> ()
zeroSetHausdorffBound m m' d1 d2 _ =
  if m <= m'
  then (if d1 >= d2 then () else if (m' - m) * d2 >= ratQ 0 then () else ())
  else (if d1 >= d2 then (if (m - m') * d1 >= ratQ 0 then () else ()) else ())

-- 3. sdf_export.forgetful_zero_erasure
{-@ forgetfulZeroErasure
      :: exported:QNum -> sidecar:QNum
      -> { v:() | (exported + sidecar) - (exported + sidecar) == 0 } @-}
forgetfulZeroErasure :: QNum -> QNum -> ()
forgetfulZeroErasure _ _ = ()

-- 4. sdf_export.omitted_bit_count_additive
{-@ omittedBitCountAdditive
      :: cellCollapseBits:{ QNum | 0 <= cellCollapseBits }
      -> channelWidthBits:{ QNum | 0 <= channelWidthBits }
      -> { v:() | 0 <= cellCollapseBits + channelWidthBits } @-}
omittedBitCountAdditive :: QNum -> QNum -> ()
omittedBitCountAdditive _ _ = ()

-- 5. sdf_export.rational_grid_lcm_exact
{-@ rationalGridLcmExact
      :: a1:QNum -> b1:QNum -> invB1:{ QNum | b1 * invB1 == 1 }
      -> a2:QNum -> b2:QNum -> invB2:{ QNum | b2 * invB2 == 1 }
      -> { v:() | a1 * invB1 == (a1 * b2) * (invB1 * invB2)
                  && a2 * invB2 == (a2 * b1) * (invB1 * invB2) } @-}
rationalGridLcmExact :: QNum -> QNum -> QNum -> QNum -> QNum -> QNum -> ()
rationalGridLcmExact _ _ _ _ _ _ = ()

-- 6. sdf_export.tolerance_enclosure_monotone
{-@ toleranceEnclosureMonotone
      :: eps':QNum -> eps:{ QNum | eps' <= eps } -> invM:{ QNum | 0 <= invM }
      -> { v:() | eps' * invM <= eps * invM } @-}
toleranceEnclosureMonotone :: QNum -> QNum -> QNum -> ()
toleranceEnclosureMonotone eps' eps invM =
  if (eps - eps') * invM >= ratQ 0 then () else ()
