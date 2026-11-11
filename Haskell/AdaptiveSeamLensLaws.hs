-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- Laws L-A, L-D and L-I on exact rationals; twin of Lean/AdaptiveSeamLensLaws.lean, Coq/AdaptiveSeamLensLaws.v and
-- Agda/AdaptiveSeamLensLaws.agda. The transfer lens restricts a fine state of 2n values to n coarse values by pairwise
-- means and prolongs by duplication (R P = id); a GENERIC pair is built from rank-two antisymmetric L and rank-one
-- positive semidefinite M. test/AdaptiveSeamLensLawsProps.hs decides the statements on random states and steps.
module AdaptiveSeamLensLaws
  ( restrict
  , prolong
  , lensPut
  , dot
  , mulVec
  , antisymOf
  , psdOf
  , orthTo
  , SeamStep (..)
  , oneIneq
  , seam_oneInequality
  , seam_refused
  ) where

import Data.Ratio (Ratio)

{-@ embed Ratio * as real @-}

-- | The restriction: pairwise means.
restrict :: [Rational] -> [Rational]
restrict (a : b : rest) = (a + b) / 2 : restrict rest
restrict _ = []

-- | The prolongation: each coarse value duplicated.
prolong :: [Rational] -> [Rational]
prolong = concatMap (\v -> [v, v])

-- | put s v = (s - P (R s)) + P v.
lensPut :: [Rational] -> [Rational] -> [Rational]
lensPut s v = zipWith (+) (zipWith (-) s (prolong (restrict s))) (prolong v)

dot :: [Rational] -> [Rational] -> Rational
dot xs ys = sum (zipWith (*) xs ys)

mulVec :: [[Rational]] -> [Rational] -> [Rational]
mulVec m x = map (`dot` x) m

-- | u v^T - v u^T, antisymmetric.
antisymOf :: [Rational] -> [Rational] -> [[Rational]]
antisymOf u v = [[ui * vj - vi * uj | (vj, uj) <- zip v u] | (ui, vi) <- zip u v]

-- | w w^T, symmetric positive semidefinite.
psdOf :: [Rational] -> [[Rational]]
psdOf w = [[wi * wj | wj <- w] | wi <- w]

-- | The component of u orthogonal to g (exact Gram-Schmidt step).
orthTo :: [Rational] -> [Rational] -> [Rational]
orthTo g u = let gg = dot g g in if gg == 0 then u else zipWith (\ui gi -> ui - dot u g / gg * gi) u g

-- | One subsystem step: free-energy change, supplied work, information.
data SeamStep = SeamStep { sdF :: Rational, sW :: Rational, sI :: Rational }
  deriving (Show)

{-@ data SeamStep = SeamStep { sdF :: Rational, sW :: Rational, sI :: Rational } @-}

-- | The one inequality with c = k_B T.
{-@ reflect oneIneq @-}
oneIneq :: Rational -> SeamStep -> Bool
oneIneq c s = sdF s <= sW s + c * sI s

-- | L-D: two admissible subsystems at one k_B T = c joined by a power-preserving interconnection (W1 + W2 = 0)
-- satisfy the one inequality with no supplied work (LiquidHaskell proof; twin of Lean seam_oneInequality).
{-@ seam_oneInequality :: c:Rational -> s1:SeamStep -> s2:SeamStep
      -> { oneIneq c s1 && oneIneq c s2 && sW s1 + sW s2 == 0 => sdF s1 + sdF s2 <= c * (sI s1 + sI s2) } @-}
seam_oneInequality :: Ratio Integer -> SeamStep -> SeamStep -> ()
seam_oneInequality _ _ _ = ()

-- | L-D refusal: a composite whose free energy rises under a power-preserving seam without information breaks one
-- subsystem's inequality (LiquidHaskell proof; twin of Lean seam_refused).
{-@ seam_refused :: c:Rational -> s1:SeamStep -> s2:SeamStep
      -> { sW s1 + sW s2 == 0 && sI s1 + sI s2 == 0 && 0 < sdF s1 + sdF s2
           => not (oneIneq c s1 && oneIneq c s2) } @-}
seam_refused :: Ratio Integer -> SeamStep -> SeamStep -> ()
seam_refused c s1 s2 = seam_oneInequality c s1 s2
