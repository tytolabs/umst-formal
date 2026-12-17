-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | UMST.FibreNetworkPsi (FORMAL-FIBRE-NETWORK-PSI-CONVEX):
-- LiquidHaskell refinement twin of Lean/FibreNetworkPsi.lean,
-- Coq/FibreNetworkPsi.v, and Agda/FibreNetworkPsi.agda (van Wyk 1946
-- fibre-network compression free energy convexity & typed domain refusal).

module UMST.FibreNetworkPsi
  ( FibreEval (..)
  , vanWykPsi
  , vanWykDpsi
  , evalVanWyk
  , vanWykPsiNonneg
  , vanWykPsiConvex
  , vanWykOutsideDomainRefused
  ) where

import UMST.CoreAdmissibleQ (QNum, ratQ)

{-@ data FibreEval = Admitted { evalPsi :: QNum } | Refused @-}
data FibreEval = Admitted { evalPsi :: QNum } | Refused deriving (Eq)

{-@ reflect vanWykPsi @-}
vanWykPsi :: QNum -> QNum -> QNum -> QNum
vanWykPsi c nu0 nu = c * (nu - nu0) * (nu - nu0) * (nu - nu0)

{-@ reflect vanWykDpsi @-}
vanWykDpsi :: QNum -> QNum -> QNum -> QNum
vanWykDpsi c nu0 nu =
  let s = c * (nu - nu0) * (nu - nu0)
  in s + s + s

{-@ reflect evalVanWyk @-}
evalVanWyk :: QNum -> QNum -> QNum -> FibreEval
evalVanWyk c nu0 nu
  | nu < nu0       = Refused
  | c < ratQ 0     = Refused
  | otherwise      = Admitted (vanWykPsi c nu0 nu)

{-@ vanWykPsiNonneg
      :: c:{ QNum | 0 <= c } -> nu0:QNum -> nu:{ QNum | nu0 <= nu }
      -> { v:() | 0 <= vanWykPsi c nu0 nu } @-}
vanWykPsiNonneg :: QNum -> QNum -> QNum -> ()
vanWykPsiNonneg _ _ _ = ()

{-@ vanWykPsiConvex
      :: c:{ QNum | 0 <= c } -> nu0:QNum
      -> nu1:{ QNum | nu0 <= nu1 } -> nu2:{ QNum | nu0 <= nu2 }
      -> sq:{ QNum | sq == (nu2 - nu1) * (nu2 - nu1) && 0 <= sq }
      -> { v:() | vanWykPsi c nu0 nu1 + vanWykDpsi c nu0 nu1 * (nu2 - nu1)
                  <= vanWykPsi c nu0 nu2 } @-}
vanWykPsiConvex :: QNum -> QNum -> QNum -> QNum -> QNum -> ()
vanWykPsiConvex _ _ _ _ _ = ()

{-@ vanWykOutsideDomainRefused
      :: c:QNum -> nu0:QNum -> nu:{ QNum | nu < nu0 }
      -> { v:() | evalVanWyk c nu0 nu == Refused } @-}
vanWykOutsideDomainRefused :: QNum -> QNum -> QNum -> ()
vanWykOutsideDomainRefused _ _ _ = ()
