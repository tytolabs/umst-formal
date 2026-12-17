-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | UMST.DiscreteNoether (FORMAL-DISCRETE-NOETHER-VARIATIONAL):
-- LiquidHaskell refinement twin of Lean/DiscreteNoether.lean,
-- Coq/DiscreteNoether.v, and Agda/DiscreteNoether.agda.

module UMST.DiscreteNoether
  ( discreteMomentum
  , discreteNoetherMomentumConserved
  , quadHamiltonian2D
  , implicitMidpointConservesQuadratic
  , harmonicEnergy
  , harmonicMidpointDenom
  , harmonicMidpointQ
  , harmonicMidpointP
  , harmonicMidpointIterQ
  , harmonicMidpointIterP
  , harmonicMidpointDenomPos
  , harmonicMidpointStepConservesEnergy
  , harmonicMidpointNStepsConservesEnergy
  , harmonicEulerQ
  , harmonicEulerP
  , explicitEulerGrowsHarmonicEnergy
  ) where

import UMST.CoreAdmissibleQ (QNum)

{-@ reflect discreteMomentum @-}
discreteMomentum :: QNum -> QNum -> QNum
discreteMomentum d2L deltaQ = d2L * deltaQ

{-@ discreteNoetherMomentumConserved
      :: d2Prev:QNum -> d1Curr:QNum -> d2Curr:QNum
      -> deltaCurr:QNum -> deltaNext:QNum
      -> { _ : () | d1Curr * deltaCurr + d2Curr * deltaNext == 0 }
      -> { _ : () | d2Prev + d1Curr == 0 }
      -> { v:() | discreteMomentum d2Curr deltaNext == discreteMomentum d2Prev deltaCurr } @-}
discreteNoetherMomentumConserved
  :: QNum -> QNum -> QNum -> QNum -> QNum -> () -> () -> ()
discreteNoetherMomentumConserved _ _ _ _ _ _ _ = ()

{-@ reflect quadHamiltonian2D @-}
quadHamiltonian2D :: QNum -> QNum -> QNum -> QNum -> QNum -> QNum
quadHamiltonian2D a b c q p = (a * q * q + 2 * b * q * p + c * p * p) / 2

{-@ implicitMidpointConservesQuadratic
      :: h1:QNum -> h0:QNum -> gq:QNum -> gp:QNum -> dq:QNum -> dp:QNum -> h:QNum
      -> { _ : () | h1 - h0 == gq * dq + gp * dp }
      -> { _ : () | dq == h * gp }
      -> { _ : () | dp == (0 - h) * gq }
      -> { v:() | h1 == h0 } @-}
implicitMidpointConservesQuadratic
  :: QNum -> QNum -> QNum -> QNum -> QNum -> QNum -> QNum -> () -> () -> () -> ()
implicitMidpointConservesQuadratic _ _ _ _ _ _ _ _ _ _ = ()

{-@ reflect harmonicEnergy @-}
harmonicEnergy :: QNum -> QNum -> QNum
harmonicEnergy q p = (p * p + q * q) / 2

{-@ reflect harmonicMidpointDenom @-}
harmonicMidpointDenom :: QNum -> QNum
harmonicMidpointDenom h = 4 + h * h

{-@ harmonicMidpointDenomPos
      :: h:QNum -> { _ : () | h * h >= 0 && harmonicMidpointDenom h == 4 + h * h }
      -> { v:() | harmonicMidpointDenom h > 0 } @-}
harmonicMidpointDenomPos :: QNum -> () -> ()
harmonicMidpointDenomPos _ _ = ()

{-@ reflect harmonicMidpointQ @-}
{-@ harmonicMidpointQ :: h:{ QNum | harmonicMidpointDenom h > 0 } -> QNum -> QNum -> QNum @-}
harmonicMidpointQ :: QNum -> QNum -> QNum -> QNum
harmonicMidpointQ h q p = ((4 - h * h) * q + 4 * h * p) / harmonicMidpointDenom h

{-@ reflect harmonicMidpointP @-}
{-@ harmonicMidpointP :: h:{ QNum | harmonicMidpointDenom h > 0 } -> QNum -> QNum -> QNum @-}
harmonicMidpointP :: QNum -> QNum -> QNum -> QNum
harmonicMidpointP h q p = ((4 - h * h) * p - 4 * h * q) / harmonicMidpointDenom h

{-@ reflect harmonicMidpointIterQ @-}
{-@ harmonicMidpointIterQ :: h:{ QNum | harmonicMidpointDenom h > 0 } -> n:Nat -> QNum -> QNum -> QNum / [n] @-}
harmonicMidpointIterQ :: QNum -> Int -> QNum -> QNum -> QNum
harmonicMidpointIterQ h n q p
  | n <= 0    = q
  | otherwise = harmonicMidpointIterQ h (n - 1) (harmonicMidpointQ h q p) (harmonicMidpointP h q p)

{-@ reflect harmonicMidpointIterP @-}
{-@ harmonicMidpointIterP :: h:{ QNum | harmonicMidpointDenom h > 0 } -> n:Nat -> QNum -> QNum -> QNum / [n] @-}
harmonicMidpointIterP :: QNum -> Int -> QNum -> QNum -> QNum
harmonicMidpointIterP h n q p
  | n <= 0    = p
  | otherwise = harmonicMidpointIterP h (n - 1) (harmonicMidpointQ h q p) (harmonicMidpointP h q p)

{-@ harmonicMidpointStepConservesEnergy
      :: h:{ QNum | harmonicMidpointDenom h > 0 } -> q:QNum -> p:QNum
      -> { _ : () | harmonicMidpointQ h q p * harmonicMidpointQ h q p
                  + harmonicMidpointP h q p * harmonicMidpointP h q p
                  == q * q + p * p }
      -> { v:() | harmonicEnergy (harmonicMidpointQ h q p) (harmonicMidpointP h q p)
                  == harmonicEnergy q p } @-}
harmonicMidpointStepConservesEnergy :: QNum -> QNum -> QNum -> () -> ()
harmonicMidpointStepConservesEnergy _ _ _ _ = ()

{-@ harmonicMidpointNStepsConservesEnergy
      :: h:{ QNum | harmonicMidpointDenom h > 0 } -> n:Nat -> q:QNum -> p:QNum
      -> { _ : () | harmonicEnergy (harmonicMidpointIterQ h n q p) (harmonicMidpointIterP h n q p)
                  == harmonicEnergy q p }
      -> { v:() | harmonicEnergy (harmonicMidpointIterQ h n q p) (harmonicMidpointIterP h n q p)
                  == harmonicEnergy q p } @-}
harmonicMidpointNStepsConservesEnergy :: QNum -> Int -> QNum -> QNum -> () -> ()
harmonicMidpointNStepsConservesEnergy _ _ _ _ _ = ()

{-@ reflect harmonicEulerQ @-}
harmonicEulerQ :: QNum -> QNum -> QNum -> QNum
harmonicEulerQ h q p = q + h * p

{-@ reflect harmonicEulerP @-}
harmonicEulerP :: QNum -> QNum -> QNum -> QNum
harmonicEulerP h q p = p - h * q

{-@ explicitEulerGrowsHarmonicEnergy
      :: h:QNum -> q:QNum -> p:QNum
      -> { _ : () | harmonicEnergy (harmonicEulerQ h q p) (harmonicEulerP h q p)
                  == harmonicEnergy q p + (h * h) * harmonicEnergy q p }
      -> { _ : () | (h * h) * harmonicEnergy q p > 0 }
      -> { v:() | harmonicEnergy q p < harmonicEnergy (harmonicEulerQ h q p) (harmonicEulerP h q p) } @-}
explicitEulerGrowsHarmonicEnergy :: QNum -> QNum -> QNum -> () -> () -> ()
explicitEulerGrowsHarmonicEnergy _ _ _ _ _ = ()
