-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | UMST.ScaleFunctor (FORMAL-SCALE-FUNCTOR-PRESERVES-ADMISSIBILITY):
-- LiquidHaskell refinement twin of Lean/ScaleFunctor.lean.
module UMST.ScaleFunctor
  ( preservesAdmissibility
  , energyBalanceUpToDissipation
  , monoidalAdditive
  , hillBoundsSandwich
  , refinementSectionId
  ) where

import UMST.CoreAdmissibleQ (QNum)

-- 1. scale_functor.preserves_admissibility
{-@ preservesAdmissibility
      :: dFine:{ QNum | 0 <= dFine } -> dCoarseOverhead:{ QNum | 0 <= dCoarseOverhead }
      -> { v:() | 0 <= dFine + dCoarseOverhead } @-}
preservesAdmissibility :: QNum -> QNum -> ()
preservesAdmissibility _ _ = ()

-- 2. scale_functor.energy_balance_up_to_dissipation
{-@ energyBalanceUpToDissipation
      :: eFine:QNum -> diss:{ QNum | 0 <= diss }
      -> { v:() | eFine - diss <= eFine } @-}
energyBalanceUpToDissipation :: QNum -> QNum -> ()
energyBalanceUpToDissipation _ _ = ()

-- 3. scale_functor.monoidal_additive
{-@ monoidalAdditive
      :: d1:QNum -> o1:QNum -> d2:QNum -> o2:QNum
      -> { v:() | (d1 + o1) + (d2 + o2) == (d1 + d2) + (o1 + o2) } @-}
monoidalAdditive :: QNum -> QNum -> QNum -> QNum -> ()
monoidalAdditive _ _ _ _ = ()

-- 4. scale_functor.hill_bounds_sandwich
{-@ hillBoundsSandwich
      :: eReuss:QNum -> eEff:{ QNum | eReuss <= eEff } -> eVoigt:{ QNum | eEff <= eVoigt }
      -> { v:() | eReuss <= eVoigt } @-}
hillBoundsSandwich :: QNum -> QNum -> QNum -> ()
hillBoundsSandwich _ _ _ = ()

-- 5. scale_functor.refinement_section_id
{-@ refinementSectionId
      :: coarsen:(f -> c) -> refine:(c -> f) -> x:c
      -> { _:() | coarsen (refine x) == x }
      -> { v:() | coarsen (refine x) == x } @-}
refinementSectionId :: (f -> c) -> (c -> f) -> c -> () -> ()
refinementSectionId _ _ _ () = ()
