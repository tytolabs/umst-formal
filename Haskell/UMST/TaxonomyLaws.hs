-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- | UMST.TaxonomyLaws (FORMAL-TAXONOMY-LAWS).
module UMST.TaxonomyLaws
  ( qMaxTl
  , galoisDiamBallIff
  , ultrametricPointwiseMaxTriangle
  , rankFoldCoarseningMonotone
  ) where

import UMST.CoreAdmissibleQ (QNum)

{-@ reflect qMaxTl @-}
{-@ qMaxTl :: a:QNum -> b:QNum -> { v:QNum | a <= v && b <= v && (v == a || v == b) } @-}
qMaxTl :: QNum -> QNum -> QNum
qMaxTl a b = if a <= b then b else a

{-@ galoisDiamBallIff
      :: d1:QNum -> d2:QNum -> h:QNum
      -> { v:() | (qMaxTl d1 d2 <= h) <=> (d1 <= h && d2 <= h) } @-}
galoisDiamBallIff :: QNum -> QNum -> QNum -> ()
galoisDiamBallIff d1 d2 _ = if d1 <= d2 then () else ()

{-@ ultrametricPointwiseMaxTriangle
      :: u1xy:QNum -> u1yz:QNum -> u1xz:{ QNum | u1xz <= qMaxTl u1xy u1yz }
      -> u2xy:QNum -> u2yz:QNum -> u2xz:{ QNum | u2xz <= qMaxTl u2xy u2yz }
      -> { v:() | qMaxTl u1xz u2xz <= qMaxTl (qMaxTl u1xy u2xy) (qMaxTl u1yz u2yz) } @-}
ultrametricPointwiseMaxTriangle :: QNum -> QNum -> QNum -> QNum -> QNum -> QNum -> ()
ultrametricPointwiseMaxTriangle u1xy u1yz u1xz u2xy u2yz u2xz =
  let mxy = qMaxTl u1xy u2xy
      myz = qMaxTl u1yz u2yz
      m   = qMaxTl mxy myz
      m1  = qMaxTl u1xy u1yz
      m2  = qMaxTl u2xy u2yz
      mxz = qMaxTl u1xz u2xz
  in if m1 <= m && m2 <= m && mxz <= m then () else ()

{-@ rankFoldCoarseningMonotone
      :: m1:{ QNum | 0 <= m1 } -> m2:{ QNum | 0 <= m2 }
      -> { v:() | m1 <= m1 + m2 && m2 <= m1 + m2 && m1 + m2 == m2 + m1 } @-}
rankFoldCoarseningMonotone :: QNum -> QNum -> ()
rankFoldCoarseningMonotone _ _ = ()
