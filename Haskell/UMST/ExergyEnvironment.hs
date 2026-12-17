-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | UMST.ExergyEnvironment (FORMAL-EXERGY-RELATIVE-TO-ENVIRONMENT):
-- LiquidHaskell refinement twin of Lean/ExergyEnvironment.lean across laws S1–S7.
module UMST.ExergyEnvironment
  ( exergy
  , netWork
  , nonnegAndZeroAtEq
  , netWorkBound
  , additiveOverTensor
  , storePositiveMetastable
  , compositionPreservesBound
  , environmentRelativeShift
  , szilardBitBound
  ) where

import UMST.CoreAdmissibleQ (QNum)

{-@ reflect exergy @-}
exergy :: QNum -> QNum -> QNum
exergy psi psiEq = psi - psiEq

{-@ reflect netWork @-}
netWork :: QNum -> QNum -> QNum
netWork workOut costIn = workOut - costIn

-- 1. exergy.nonneg_and_zero_at_eq
{-@ nonnegAndZeroAtEq
      :: psi:QNum -> psiEq:{ QNum | psiEq <= psi }
      -> { v:() | 0 <= exergy psi psiEq && exergy psiEq psiEq == 0 } @-}
nonnegAndZeroAtEq :: QNum -> QNum -> ()
nonnegAndZeroAtEq _ _ = ()

-- 2. exergy.net_work_bound
{-@ netWorkBound
      :: psi:QNum -> psiEq:QNum
      -> workOut:{ QNum | workOut <= exergy psi psiEq }
      -> landauer:{ QNum | 0 <= landauer }
      -> measureFb:{ QNum | 0 <= measureFb }
      -> costIn:{ QNum | landauer + measureFb <= costIn }
      -> { v:() | netWork workOut costIn <= exergy psi psiEq } @-}
netWorkBound :: QNum -> QNum -> QNum -> QNum -> QNum -> QNum -> ()
netWorkBound _ _ _ _ _ _ = ()

-- 3. exergy.additive_over_tensor
{-@ additiveOverTensor
      :: psi1:QNum -> psi2:QNum -> psiEq1:QNum -> psiEq2:QNum
      -> { v:() | exergy (psi1 + psi2) (psiEq1 + psiEq2) == exergy psi1 psiEq1 + exergy psi2 psiEq2 } @-}
additiveOverTensor :: QNum -> QNum -> QNum -> QNum -> ()
additiveOverTensor _ _ _ _ = ()

-- 4. exergy.store_positive_metastable
{-@ storePositiveMetastable
      :: psi:QNum -> psiEq:{ QNum | psiEq < psi }
      -> { v:() | 0 < exergy psi psiEq } @-}
storePositiveMetastable :: QNum -> QNum -> ()
storePositiveMetastable _ _ = ()

-- 5. exergy.composition_preserves_bound
{-@ compositionPreservesBound
      :: w1:QNum -> c1:QNum -> e1:{ QNum | netWork w1 c1 <= e1 }
      -> w2:QNum -> c2:QNum -> e2:{ QNum | netWork w2 c2 <= e2 }
      -> { v:() | netWork (w1 + w2) (c1 + c2) <= e1 + e2 } @-}
compositionPreservesBound :: QNum -> QNum -> QNum -> QNum -> QNum -> QNum -> ()
compositionPreservesBound _ _ _ _ _ _ = ()

-- 6. exergy.environment_relative_shift
{-@ environmentRelativeShift
      :: psi:QNum -> psiEq1:QNum -> psiEq2:QNum
      -> { v:() | exergy psi psiEq2 == exergy psi psiEq1 + (psiEq1 - psiEq2) } @-}
environmentRelativeShift :: QNum -> QNum -> QNum -> ()
environmentRelativeShift _ _ _ = ()

-- 7. exergy.szilard_bit_bound
{-@ szilardBitBound
      :: kTln2:{ QNum | 0 <= kTln2 }
      -> workOut:{ QNum | workOut <= kTln2 }
      -> costIn:{ QNum | 0 <= costIn }
      -> { v:() | netWork workOut costIn <= kTln2 } @-}
szilardBitBound :: QNum -> QNum -> QNum -> ()
szilardBitBound _ _ _ = ()
