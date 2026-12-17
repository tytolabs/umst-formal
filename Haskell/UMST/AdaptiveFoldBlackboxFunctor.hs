-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | UMST.AdaptiveFoldBlackboxFunctor (FOLD-BLACKBOX-FUNCTOR, Law L-C, Baez-Fong):
-- LiquidHaskell refinement twin of Lean/AdaptiveFoldBlackboxFunctor.lean,
-- Coq/AdaptiveFoldBlackboxFunctor.v, and Agda/AdaptiveFoldBlackboxFunctor.agda.
module UMST.AdaptiveFoldBlackboxFunctor
  ( blackboxPower
  , blackboxPreservesPassivity
  , blackboxParallelFunctorLaw
  , blackboxSeriesFunctorLaw
  ) where

import UMST.CoreAdmissibleQ (QNum)

{-@ reflect blackboxPower @-}
blackboxPower :: QNum -> QNum -> QNum
blackboxPower g x = g * x * x

{-@ blackboxPreservesPassivity
      :: g:{ QNum | 0 <= g } -> x:QNum
      -> { v:() | 0 <= blackboxPower g x } @-}
blackboxPreservesPassivity :: QNum -> QNum -> ()
blackboxPreservesPassivity _ x = if x * x >= 0 then () else ()

{-@ blackboxParallelFunctorLaw
      :: g1:{ QNum | 0 <= g1 } -> g2:{ QNum | 0 <= g2 } -> x:QNum
      -> { v:() | blackboxPower (g1 + g2) x == blackboxPower g1 x + blackboxPower g2 x
                  && 0 <= blackboxPower (g1 + g2) x } @-}
blackboxParallelFunctorLaw :: QNum -> QNum -> QNum -> ()
blackboxParallelFunctorLaw _ _ x = if x * x >= 0 then () else ()

{-@ blackboxSeriesFunctorLaw
      :: r1:QNum -> r2:QNum -> j:QNum
      -> g:{ QNum | g < 0 } -> x:{ QNum | x /= 0 }
      -> { v:() | blackboxPower (r1 + r2) j == blackboxPower r1 j + blackboxPower r2 j
                  && blackboxPower g x < 0 } @-}
blackboxSeriesFunctorLaw :: QNum -> QNum -> QNum -> QNum -> QNum -> ()
blackboxSeriesFunctorLaw _ _ _ _ x = if x > 0 then () else ()
