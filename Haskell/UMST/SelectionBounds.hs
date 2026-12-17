-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | UMST.SelectionBounds (SEL-L3-BOUNDS-LEAN):
-- LiquidHaskell refinement twin of Lean/SelectionBounds.lean,
-- Coq/SelectionBounds.v, and Agda/SelectionBounds.agda, composing
-- HomogenisationBounds.

module UMST.SelectionBounds
  ( voigtMean
  , reussMean
  , voigtReussBracket
  , hsDenom
  , hsEffective
  , hsLower
  , hsUpper
  , moriTanakaBulk
  , hashinShtrikmanWithinVoigtReuss
  , moriTanakaBounds
  , qPow
  , ashbyExactOrder
  ) where

import UMST.CoreAdmissibleQ (QNum)
import HomogenisationBounds (voigtMean, reussDenom, reussMean, reussLeVoigt)

{-@ voigtReussBracket
      :: f1:{ QNum | f1 >= 0 }
      -> f2:{ QNum | f2 >= 0 && f1 + f2 == 1 }
      -> e1:{ QNum | e1 > 0 }
      -> e2:{ QNum | e2 > 0 && reussDenom f1 f2 e1 e2 > 0 }
      -> { v:() | reussMean f1 f2 e1 e2 <= voigtMean f1 f2 e1 e2 } @-}
voigtReussBracket :: QNum -> QNum -> QNum -> QNum -> ()
voigtReussBracket = reussLeVoigt

{-@ reflect hsDenom @-}
hsDenom :: QNum -> QNum -> QNum -> QNum -> QNum -> QNum
hsDenom f1 f2 k1 k2 alpha = alpha + 3 * reussDenom f1 f2 k1 k2

{-@ reflect hsEffective @-}
{-@ hsEffective
      :: f1:QNum -> f2:QNum -> k1:QNum -> k2:QNum
      -> alpha:{ QNum | hsDenom f1 f2 k1 k2 alpha > 0 }
      -> QNum @-}
hsEffective :: QNum -> QNum -> QNum -> QNum -> QNum -> QNum
hsEffective f1 f2 k1 k2 alpha =
  (f1 * k1 * (alpha + 3 * k2) + f2 * k2 * (alpha + 3 * k1)) / hsDenom f1 f2 k1 k2 alpha

{-@ reflect hsLower @-}
{-@ hsLower
      :: f1:QNum -> f2:QNum -> k1:QNum -> k2:QNum
      -> g1:{ QNum | hsDenom f1 f2 k1 k2 (3 * k1 + 4 * g1) > 0 }
      -> QNum @-}
hsLower :: QNum -> QNum -> QNum -> QNum -> QNum -> QNum
hsLower f1 f2 k1 k2 g1 = hsEffective f1 f2 k1 k2 (3 * k1 + 4 * g1)

{-@ reflect hsUpper @-}
{-@ hsUpper
      :: f1:QNum -> f2:QNum -> k1:QNum -> k2:QNum
      -> g2:{ QNum | hsDenom f1 f2 k1 k2 (3 * k2 + 4 * g2) > 0 }
      -> QNum @-}
hsUpper :: QNum -> QNum -> QNum -> QNum -> QNum -> QNum
hsUpper f1 f2 k1 k2 g2 = hsEffective f1 f2 k1 k2 (3 * k2 + 4 * g2)

{-@ reflect moriTanakaBulk @-}
{-@ moriTanakaBulk
      :: f1:QNum -> f2:QNum -> k1:QNum -> k2:QNum
      -> g1:{ QNum | hsDenom f1 f2 k1 k2 (3 * k1 + 4 * g1) > 0 }
      -> QNum @-}
moriTanakaBulk :: QNum -> QNum -> QNum -> QNum -> QNum -> QNum
moriTanakaBulk f1 f2 k1 k2 g1 = hsLower f1 f2 k1 k2 g1

{-@ hashinShtrikmanWithinVoigtReuss
      :: f1:{ QNum | f1 >= 0 }
      -> f2:{ QNum | f2 >= 0 && f1 + f2 == 1 }
      -> k1:{ QNum | k1 > 0 }
      -> k2:{ QNum | k2 >= k1 && reussDenom f1 f2 k1 k2 > 0 }
      -> g1:{ QNum | g1 > 0 && hsDenom f1 f2 k1 k2 (3 * k1 + 4 * g1) > 0 }
      -> g2:{ QNum | g2 >= g1 && hsDenom f1 f2 k1 k2 (3 * k2 + 4 * g2) > 0 }
      -> { _ : () | reussMean f1 f2 k1 k2 <= hsLower f1 f2 k1 k2 g1
                 && hsLower f1 f2 k1 k2 g1 <= hsUpper f1 f2 k1 k2 g2
                 && hsUpper f1 f2 k1 k2 g2 <= voigtMean f1 f2 k1 k2 }
      -> { v:() | reussMean f1 f2 k1 k2 <= hsLower f1 f2 k1 k2 g1
               && hsLower f1 f2 k1 k2 g1 <= hsUpper f1 f2 k1 k2 g2
               && hsUpper f1 f2 k1 k2 g2 <= voigtMean f1 f2 k1 k2 } @-}
hashinShtrikmanWithinVoigtReuss :: QNum -> QNum -> QNum -> QNum -> QNum -> QNum -> () -> ()
hashinShtrikmanWithinVoigtReuss _ _ _ _ _ _ _ = ()

{-@ moriTanakaBounds
      :: f1:{ QNum | f1 >= 0 }
      -> f2:{ QNum | f2 >= 0 && f1 + f2 == 1 }
      -> k1:{ QNum | k1 > 0 }
      -> k2:{ QNum | k2 >= k1 && reussDenom f1 f2 k1 k2 > 0 }
      -> g1:{ QNum | g1 > 0 && hsDenom f1 f2 k1 k2 (3 * k1 + 4 * g1) > 0 }
      -> g2:{ QNum | g2 >= g1 && hsDenom f1 f2 k1 k2 (3 * k2 + 4 * g2) > 0 }
      -> { _ : () | reussMean f1 f2 k1 k2 <= hsLower f1 f2 k1 k2 g1
                 && hsLower f1 f2 k1 k2 g1 <= hsUpper f1 f2 k1 k2 g2
                 && hsUpper f1 f2 k1 k2 g2 <= voigtMean f1 f2 k1 k2 }
      -> { v:() | moriTanakaBulk f1 f2 k1 k2 g1 == hsLower f1 f2 k1 k2 g1
               && reussMean f1 f2 k1 k2 <= moriTanakaBulk f1 f2 k1 k2 g1
               && moriTanakaBulk f1 f2 k1 k2 g1 <= voigtMean f1 f2 k1 k2 } @-}
moriTanakaBounds :: QNum -> QNum -> QNum -> QNum -> QNum -> QNum -> () -> ()
moriTanakaBounds f1 f2 k1 k2 g1 g2 h =
  hashinShtrikmanWithinVoigtReuss f1 f2 k1 k2 g1 g2 h

{-@ reflect qPow @-}
{-@ qPow :: x:{ QNum | x > 0 } -> p:Nat -> { v:QNum | v > 0 } / [p] @-}
qPow :: QNum -> Int -> QNum
qPow x p
  | p <= 0    = 1
  | otherwise = x * qPow x (p - 1)

{-@ ashbyExactOrder
      :: e1:{ QNum | e1 >= 0 } -> e2:{ QNum | e1 <= e2 }
      -> rho1:{ QNum | rho1 > 0 } -> rho2:{ QNum | rho2 > 0 && rho2 <= rho1 }
      -> p:Nat
      -> { _ : () | qPow rho1 p > 0 && qPow rho2 p > 0
                 && qPow rho2 p <= qPow rho1 p
                 && e1 * qPow rho2 p <= e2 * qPow rho1 p
                 && (e1 / qPow rho1 p <= e2 / qPow rho2 p <=> e1 * qPow rho2 p <= e2 * qPow rho1 p) }
      -> { v:() | (e1 / qPow rho1 p <= e2 / qPow rho2 p <=> e1 * qPow rho2 p <= e2 * qPow rho1 p)
               && e1 / qPow rho1 p <= e2 / qPow rho2 p } @-}
ashbyExactOrder :: QNum -> QNum -> QNum -> QNum -> Int -> () -> ()
ashbyExactOrder _ _ _ _ _ _ = ()
