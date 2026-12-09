-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- | Haskell twin of Lean/Crypto/EUF_CMA.lean (FORMAL-CRYPTO-NO-VACUOUS-STATEMENT; DRAFT on wip/pq-fable).
-- A scheme carries its verify and its EUF-CMA assumption as a typed hypothesis; it contains no adversary.
module UMST.Crypto.EUF_CMA
  ( Scheme (..)
  , mldsaUnforgeability
  ) where

import UMST.Crypto.CryptoHypothesis (Hypothesis, Record)

data Scheme pk msg sig = Scheme
  { verify :: pk -> msg -> sig -> Bool
  , hypothesis :: Record
  , hyp :: Hypothesis
  }

-- | crypto.euf_cma.from_hypothesis
mldsaUnforgeability :: Scheme pk msg sig -> Hypothesis
mldsaUnforgeability = hyp
