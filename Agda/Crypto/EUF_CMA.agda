-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- UMST — Agda twin of Lean/Crypto/EUF_CMA.lean (FORMAL-CRYPTO-NO-VACUOUS-STATEMENT; DRAFT on wip/pq-fable).
module Crypto.EUF_CMA where

open import Data.Bool using (Bool)
open import Crypto.CryptoHypothesis using (Record′; Hypothesis)

record Scheme : Set₁ where
  field
    Signature Message PublicKey : Set
    verify     : PublicKey → Message → Signature → Bool
    hypothesis : Record′
    hyp        : Hypothesis

-- **crypto.euf_cma.from_hypothesis**
MLDSAUnforgeability : Scheme → Hypothesis
MLDSAUnforgeability S = Scheme.hyp S
