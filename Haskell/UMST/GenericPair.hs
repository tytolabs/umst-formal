-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | UMST.GenericPair (FORMAL-GENERIC-PAIR-CONSERVING-HALF):
-- LiquidHaskell refinement twin of Lean/GenericPair.lean.
module UMST.GenericPair
  ( poissonConservesEnergy
  , frictionEntropyNondecreasing
  , degeneracyEnergyConserved
  , degeneracyEntropyMonotone
  , freeEnergyLyapunov
  ) where

import UMST.CoreAdmissibleQ (QNum, ratQ)

-- 1. generic_pair.poisson_conserves_energy
{-@ poissonConservesEnergy
      :: l:QNum -> e1:QNum -> e2:QNum
      -> { v:() | e1 * (l * e2) + e2 * ((0 - l) * e1) == 0 } @-}
poissonConservesEnergy :: QNum -> QNum -> QNum -> ()
poissonConservesEnergy _ _ _ = ()

-- 2. generic_pair.friction_entropy_nondecreasing
{-@ frictionEntropyNondecreasing
      :: m1:{ QNum | 0 <= m1 } -> m2:{ QNum | 0 <= m2 } -> s1:QNum -> s2:QNum
      -> { v:() | 0 <= m1 * (s1 * s1) + m2 * (s2 * s2) } @-}
frictionEntropyNondecreasing :: QNum -> QNum -> QNum -> QNum -> ()
frictionEntropyNondecreasing m1 m2 s1 s2 =
  if m1 >= ratQ 0 && m2 >= ratQ 0 && s1 * s1 >= ratQ 0 && s2 * s2 >= ratQ 0
  then () else ()

-- 3. generic_pair.degeneracy_energy_conserved
{-@ degeneracyEnergyConserved
      :: eDotL:{ QNum | eDotL == 0 } -> eDotM:{ QNum | eDotM == 0 }
      -> { v:() | eDotL + eDotM == 0 } @-}
degeneracyEnergyConserved :: QNum -> QNum -> ()
degeneracyEnergyConserved _ _ = ()

-- 4. generic_pair.degeneracy_entropy_monotone
{-@ degeneracyEntropyMonotone
      :: sDotL:{ QNum | sDotL == 0 } -> sDotM:{ QNum | 0 <= sDotM }
      -> { v:() | 0 <= sDotL + sDotM } @-}
degeneracyEntropyMonotone :: QNum -> QNum -> ()
degeneracyEntropyMonotone _ _ = ()

-- 5. generic_pair.free_energy_lyapunov
{-@ freeEnergyLyapunov
      :: eDot:{ QNum | eDot == 0 } -> temp:{ QNum | 0 <= temp } -> sDot:{ QNum | 0 <= sDot }
      -> { v:() | eDot - temp * sDot <= 0 } @-}
freeEnergyLyapunov :: QNum -> QNum -> QNum -> ()
freeEnergyLyapunov _ temp sDot =
  if temp * sDot >= ratQ 0 then () else ()
