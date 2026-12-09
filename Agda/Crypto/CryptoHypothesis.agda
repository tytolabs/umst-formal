-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- UMST — Agda twin of Lean/Crypto/CryptoHypothesis.lean (FORMAL-CRYPTO-NO-VACUOUS-STATEMENT; DRAFT on wip/pq-fable).
module Crypto.CryptoHypothesis where

open import Data.String using (String)

record Record′ : Set where
  constructor mkRecord
  field provenance : String

data Game : Set where
  collisionResistance eufCma sufCma indCca2 : Game

-- a typed absence naming the filed cell that supplies the value
record Absent : Set where
  constructor mkAbsent
  field followUp : String

data Kind : Set where
  computational : Game → String → Kind
  cited         : String → Kind
  bridge        : Kind

-- **crypto.hypothesis.record**
record Hypothesis : Set where
  constructor mkHypothesis
  field
    record′   : Record′
    kind      : Kind
    semantics : Absent
