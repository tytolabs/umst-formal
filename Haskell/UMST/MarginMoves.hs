-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | UMST.MarginMoves (FORMAL-MARGIN-MOVES-MONOTONE-AND-TERMINATING):
-- LiquidHaskell refinement twin of Lean/MarginMoves.lean across all 14 laws.
module UMST.MarginMoves
  ( normMargin
  , minQ
  , maxQ
  , lex3Lt
  , idFn
  , compFn
  , restrictFn
  , strengthenMonotone
  , minOverActionsMonotone
  , designBarrierInvariant
  , lexMeasureDecreases
  , subcombinationSecondLaw
  , symmetricBZero
  , balancedA16Zero
  , hertzEnergyConvex
  , restrictId
  , restrictComp
  , coarsenConservative
  , minOverStagesMonotone
  , handoffChainSecondLaw
  , toleranceBallAdmissible
  ) where

import UMST.CoreAdmissibleQ (QNum, ratQ)

{-@ reflect normMargin @-}
normMargin :: QNum -> QNum -> QNum -> QNum
normMargin cap dem invScale = (cap - dem) * invScale

{-@ reflect minQ @-}
minQ :: QNum -> QNum -> QNum
minQ a b = if a <= b then a else b

{-@ reflect maxQ @-}
maxQ :: QNum -> QNum -> QNum
maxQ a b = if a >= b then a else b

{-@ reflect lex3Lt @-}
lex3Lt :: Int -> Int -> Int -> Int -> Int -> Int -> Bool
lex3Lt v' n' c' v n c =
  v' < v || (v' == v && n' < n) || (v' == v && n' == n && c' < c)

{-@ reflect idFn @-}
idFn :: p -> p
idFn x = x

{-@ reflect compFn @-}
compFn :: (q -> r) -> (p -> q) -> p -> r
compFn g f x = g (f x)

{-@ reflect restrictFn @-}
restrictFn :: (p -> q) -> (q -> s) -> p -> s
restrictFn f s p = s (f p)

-- 1. margin.strengthen_monotone
{-@ strengthenMonotone
      :: cap:QNum -> cap':{ QNum | cap <= cap' }
      -> dem:QNum -> dem':{ QNum | dem' <= dem }
      -> invScale:{ QNum | 0 <= invScale }
      -> { v:() | normMargin cap dem invScale <= normMargin cap' dem' invScale } @-}
strengthenMonotone :: QNum -> QNum -> QNum -> QNum -> QNum -> ()
strengthenMonotone cap cap' dem dem' invScale =
  if (cap' - dem') - (cap - dem) >= 0 && invScale >= 0 then () else ()

-- 2. margin.min_over_actions_monotone
{-@ minOverActionsMonotone
      :: m1:QNum -> m1':{ QNum | m1 <= m1' }
      -> m2:QNum -> m2':{ QNum | m2 <= m2' }
      -> { v:() | minQ m1 m2 <= minQ m1' m2' } @-}
minOverActionsMonotone :: QNum -> QNum -> QNum -> QNum -> ()
minOverActionsMonotone m1 m1' m2 m2' =
  if m1 <= m2
  then (if m1' <= m2' then () else ())
  else (if m1' <= m2' then () else ())

-- 3. margin.design_barrier_invariant
{-@ designBarrierInvariant
      :: h1:{ QNum | 0 <= h1 } -> h2:{ QNum | 0 <= h2 }
      -> a1:{ QNum | 0 <= a1 && a1 <= 1 } -> a2:{ QNum | 0 <= a2 && a2 <= 1 }
      -> h1':{ QNum | (1 - a1) * h1 <= h1' }
      -> h2':{ QNum | (1 - a2) * h2 <= h2' }
      -> { v:() | (1 - maxQ a1 a2) * minQ h1 h2 <= minQ h1' h2' } @-}
designBarrierInvariant :: QNum -> QNum -> QNum -> QNum -> QNum -> QNum -> ()
designBarrierInvariant h1 h2 a1 a2 h1' h2' =
  let _m = minQ h1 h2
      _a = maxQ a1 a2
      _m' = minQ h1' h2'
  in if _m <= h1 && _m <= h2 && (ratQ 1 - _a) >= ratQ 0 && _a >= a1 && _a >= a2
     then if h1' <= h2' then () else ()
     else ()

-- 4. architecture.lex_measure_decreases
{-@ lexMeasureDecreases
      :: v:Nat -> n:Nat -> c:Nat -> v':Nat -> n':Nat -> c':Nat
      -> { _:() | v' < v || (v' == v && n' < n) || (v' == v && n' == n && c' < c) }
      -> { pf:() | lex3Lt v' n' c' v n c } @-}
lexMeasureDecreases :: Int -> Int -> Int -> Int -> Int -> Int -> () -> ()
lexMeasureDecreases _ _ _ _ _ _ () = ()

-- 5. gsm_composition.subcombination_secondLaw
{-@ subcombinationSecondLaw
      :: d1:{ QNum | 0 <= d1 } -> d2:{ QNum | 0 <= d2 } -> g:{ QNum | 0 <= g }
      -> { v:() | 0 <= d1 + g && 0 <= d1 + d2 + g } @-}
subcombinationSecondLaw :: QNum -> QNum -> QNum -> ()
subcombinationSecondLaw _ _ _ = ()

-- 6. laminate.symmetric_B_zero
{-@ symmetricBZero
      :: q:QNum -> z:QNum -> h:QNum
      -> { v:() | q * ((z + h) * (z + h) - z * z)
                  + q * ((0 - z) * (0 - z) - (0 - (z + h)) * (0 - (z + h))) == 0 } @-}
symmetricBZero :: QNum -> QNum -> QNum -> ()
symmetricBZero _ _ _ = ()

-- 7. laminate.balanced_A16_zero
{-@ balancedA16Zero
      :: h:QNum -> q16:QNum
      -> { v:() | h * q16 + h * (0 - q16) == 0 } @-}
balancedA16Zero :: QNum -> QNum -> ()
balancedA16Zero _ _ = ()

-- 8. contact.hertz_energy_convex
{-@ hertzEnergyConvex
      :: k:{ QNum | 0 <= k } -> t:{ QNum | 0 <= t && t <= 1 } -> x:QNum -> y:QNum
      -> { v:() | 0 <= k * x * x
                  && k * (t * x + (1 - t) * y) * (t * x + (1 - t) * y)
                     <= t * (k * x * x) + (1 - t) * (k * y * y) } @-}
hertzEnergyConvex :: QNum -> QNum -> QNum -> QNum -> ()
hertzEnergyConvex k t x y =
  if k >= ratQ 0 && x * x >= ratQ 0 && t * (ratQ 1 - t) >= ratQ 0 && (x - y) * (x - y) >= ratQ 0
  then () else ()

-- 9. sheaf.restrict_id
{-@ restrictId
      :: s:(p -> s) -> x:p
      -> { v:() | restrictFn idFn s x == s x } @-}
restrictId :: (p -> s) -> p -> ()
restrictId _ _ = ()

-- 10. sheaf.restrict_comp
{-@ restrictComp
      :: f:(p -> q) -> g:(q -> r) -> s:(r -> s) -> x:p
      -> { v:() | restrictFn (compFn g f) s x == restrictFn f (restrictFn g s) x } @-}
restrictComp :: (p -> q) -> (q -> r) -> (r -> s) -> p -> ()
restrictComp _ _ _ _ = ()

-- 11. margin.coarsen_conservative
{-@ coarsenConservative
      :: cap:QNum -> demFine:QNum -> demCoarseHi:{ QNum | demFine <= demCoarseHi }
      -> invScale:{ QNum | 0 <= invScale }
      -> { v:() | normMargin cap demCoarseHi invScale <= normMargin cap demFine invScale } @-}
coarsenConservative :: QNum -> QNum -> QNum -> QNum -> ()
coarsenConservative cap demFine demCoarseHi invScale =
  strengthenMonotone cap cap demCoarseHi demFine invScale

-- 12. lifecycle.min_over_stages_monotone
{-@ minOverStagesMonotone
      :: s1:QNum -> s1':{ QNum | s1 <= s1' }
      -> s2:QNum -> s2':{ QNum | s2 <= s2' }
      -> { v:() | minQ s1 s2 <= minQ s1' s2' } @-}
minOverStagesMonotone :: QNum -> QNum -> QNum -> QNum -> ()
minOverStagesMonotone = minOverActionsMonotone

-- 13. lifecycle.handoff_chain_secondLaw
{-@ handoffChainSecondLaw
      :: d1:{ QNum | 0 <= d1 } -> d2:{ QNum | 0 <= d2 }
      -> { v:() | 0 <= d1 + d2 } @-}
handoffChainSecondLaw :: QNum -> QNum -> ()
handoffChainSecondLaw _ _ = ()

-- 14. margin.tolerance_ball_admissible
{-@ toleranceBallAdmissible
      :: lo:{ QNum | 0 <= lo } -> m:{ QNum | lo <= m }
      -> { v:() | 0 <= m } @-}
toleranceBallAdmissible :: QNum -> QNum -> ()
toleranceBallAdmissible _ _ = ()
