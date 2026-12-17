-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | UMST.LaminateAbd (CONTINUUM-PLY-PSI-TWILL-ABD):
-- LiquidHaskell refinement twin of all 12 theorems in Lean/LaminateAbd.lean.
module UMST.LaminateAbd
  ( HalfPly (..)
  , twiceBUpper
  , twiceBLower
  , twicePsiQ
  , crossQ
  , laminateTwicePsiQ
  , twiceBPairCancels
  , abdSymmetricBZero
  , abdSymmetricOddBZero
  , twicePsiZero
  , crossSymm
  , twicePsiAdd
  , crossSmul
  , twicePsiSmul
  , twicePsiChordGap
  , abdBlockSymm
  , abdChordConvex
  , laminatePsiChordConvex
  ) where

import UMST.CoreAdmissibleQ (QNum, ratQ)

{-@ data HalfPly = HalfPly { plyQ :: QNum, plyH :: QNum } @-}
data HalfPly = HalfPly { plyQ :: QNum, plyH :: QNum } deriving (Eq)

{-@ reflect twiceBUpper @-}
twiceBUpper :: [HalfPly] -> QNum -> QNum
twiceBUpper [] _ = ratQ 0
twiceBUpper (HalfPly q h : ps) z =
  q * ((z + h) * (z + h) - z * z) + twiceBUpper ps (z + h)

{-@ reflect twiceBLower @-}
twiceBLower :: [HalfPly] -> QNum -> QNum
twiceBLower [] _ = ratQ 0
twiceBLower (HalfPly q h : ps) z =
  q * ((ratQ 0 - z) * (ratQ 0 - z) - (ratQ 0 - (z + h)) * (ratQ 0 - (z + h))) + twiceBLower ps (z + h)

{-@ reflect twicePsiQ @-}
twicePsiQ :: QNum -> QNum -> QNum
twicePsiQ k x = k * x * x

{-@ reflect crossQ @-}
crossQ :: QNum -> QNum -> QNum -> QNum
crossQ k x y = x * (k * y)

{-@ reflect laminateTwicePsiQ @-}
laminateTwicePsiQ :: QNum -> QNum -> QNum -> QNum -> QNum
laminateTwicePsiQ k1 k2 e k = twicePsiQ k1 e + twicePsiQ k2 k

-- 1. laminate_abd.twiceB_pair_cancels
{-@ twiceBPairCancels
      :: p:HalfPly -> z:QNum
      -> { v:() | plyQ p * ((z + plyH p) * (z + plyH p) - z * z)
                  + plyQ p * ((0 - z) * (0 - z) - (0 - (z + plyH p)) * (0 - (z + plyH p))) == 0 } @-}
twiceBPairCancels :: HalfPly -> QNum -> ()
twiceBPairCancels (HalfPly _ _) _ = ()

-- 2. laminate_abd.abd_symmetric_B_zero
{-@ abdSymmetricBZero
      :: half:[HalfPly] -> z:QNum
      -> { v:() | twiceBUpper half z + twiceBLower half z == 0 } @-}
abdSymmetricBZero :: [HalfPly] -> QNum -> ()
abdSymmetricBZero [] _ = ()
abdSymmetricBZero (HalfPly q h : ps) z =
  case twiceBPairCancels (HalfPly q h) z of
    () -> abdSymmetricBZero ps (z + h)

-- 3. laminate_abd.abd_symmetric_odd_B_zero
{-@ abdSymmetricOddBZero
      :: half:[HalfPly] -> qMid:QNum -> m:QNum
      -> { v:() | twiceBUpper half m + qMid * (m * m - (0 - m) * (0 - m)) + twiceBLower half m == 0 } @-}
abdSymmetricOddBZero :: [HalfPly] -> QNum -> QNum -> ()
abdSymmetricOddBZero half _ m = abdSymmetricBZero half m

-- 4. laminate_abd.twicePsi_zero
{-@ twicePsiZero :: k:QNum -> { v:() | twicePsiQ k 0 == 0 } @-}
twicePsiZero :: QNum -> ()
twicePsiZero _ = ()

-- 5. laminate_abd.cross_symm
{-@ crossSymm :: k:QNum -> x:QNum -> y:QNum -> { v:() | crossQ k y x == crossQ k x y } @-}
crossSymm :: QNum -> QNum -> QNum -> ()
crossSymm _ _ _ = ()

-- 6. laminate_abd.twicePsi_add
{-@ twicePsiAdd
      :: k:QNum -> x:QNum -> y:QNum
      -> { v:() | twicePsiQ k (x + y) == twicePsiQ k x + twicePsiQ k y + crossQ k x y + crossQ k x y } @-}
twicePsiAdd :: QNum -> QNum -> QNum -> ()
twicePsiAdd _ _ _ = ()

-- 7. laminate_abd.cross_smul
{-@ crossSmul
      :: k:QNum -> a:QNum -> b:QNum -> x:QNum -> y:QNum
      -> { v:() | crossQ k (a * x) (b * y) == a * b * crossQ k x y } @-}
crossSmul :: QNum -> QNum -> QNum -> QNum -> QNum -> ()
crossSmul _ _ _ _ _ = ()

-- 8. laminate_abd.twicePsi_smul
{-@ twicePsiSmul
      :: k:QNum -> a:QNum -> x:QNum
      -> { v:() | twicePsiQ k (a * x) == a * a * twicePsiQ k x } @-}
twicePsiSmul :: QNum -> QNum -> QNum -> ()
twicePsiSmul _ _ _ = ()

-- 9. laminate_abd.twicePsi_chord_gap
{-@ twicePsiChordGap
      :: k:QNum -> t:QNum -> x:QNum -> y:QNum
      -> { v:() | t * twicePsiQ k x + (1 - t) * twicePsiQ k y
                  - twicePsiQ k (t * x + (1 - t) * y)
                  == t * (1 - t) * twicePsiQ k (x - y) } @-}
twicePsiChordGap :: QNum -> QNum -> QNum -> QNum -> ()
twicePsiChordGap _ _ _ _ = ()

-- 10. laminate_abd.abd_block_symm
{-@ abdBlockSymm
      :: a12:QNum -> a21:{ QNum | a12 == a21 }
      -> d12:QNum -> d21:{ QNum | d12 == d21 }
      -> { v:() | a21 == a12 && d21 == d12 } @-}
abdBlockSymm :: QNum -> QNum -> QNum -> QNum -> ()
abdBlockSymm _ _ _ _ = ()

-- 11. laminate_abd.abd_chord_convex
{-@ abdChordConvex
      :: k:{ QNum | 0 <= k } -> t:{ QNum | 0 <= t && t <= 1 } -> x:QNum -> y:QNum
      -> { v:() | twicePsiQ k (t * x + (1 - t) * y)
                  <= t * twicePsiQ k x + (1 - t) * twicePsiQ k y } @-}
abdChordConvex :: QNum -> QNum -> QNum -> QNum -> ()
abdChordConvex k t x y =
  if t * (ratQ 1 - t) >= ratQ 0 && (x - y) * (x - y) >= ratQ 0 && twicePsiQ k (x - y) >= ratQ 0
  then twicePsiChordGap k t x y
  else ()

-- 12. laminate_abd.laminate_psi_chord_convex
{-@ laminatePsiChordConvex
      :: k1:{ QNum | 0 <= k1 } -> k2:{ QNum | 0 <= k2 }
      -> t:{ QNum | 0 <= t && t <= 1 }
      -> e1:QNum -> c1:QNum -> e2:QNum -> c2:QNum
      -> { v:() | laminateTwicePsiQ k1 k2 (t * e1 + (1 - t) * e2) (t * c1 + (1 - t) * c2)
                  <= t * laminateTwicePsiQ k1 k2 e1 c1 + (1 - t) * laminateTwicePsiQ k1 k2 e2 c2 } @-}
laminatePsiChordConvex :: QNum -> QNum -> QNum -> QNum -> QNum -> QNum -> QNum -> ()
laminatePsiChordConvex k1 k2 t e1 c1 e2 c2 =
  case abdChordConvex k1 t e1 e2 of
    () -> abdChordConvex k2 t c1 c2
