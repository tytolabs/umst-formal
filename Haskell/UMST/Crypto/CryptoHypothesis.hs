-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- | Haskell twin of Lean/Crypto/CryptoHypothesis.lean (FORMAL-CRYPTO-NO-VACUOUS-STATEMENT; DRAFT on wip/pq-fable).
-- crypto.hypothesis.record: an assumption is a value with a kind and a typed Absent for its game semantics.
module UMST.Crypto.CryptoHypothesis
  ( Record (..)
  , Game (..)
  , Absent (..)
  , Kind (..)
  , Hypothesis (..)
  ) where

newtype Record = Record {provenance :: String} deriving (Eq, Show)

data Game = CollisionResistance | EufCma | SufCma | IndCca2 deriving (Eq, Show, Enum, Bounded)

-- | A typed absence naming the filed cell that supplies the value.
newtype Absent = Absent {followUp :: String} deriving (Eq, Show)

data Kind = Computational Game String | Cited String | Bridge deriving (Eq, Show)

-- | crypto.hypothesis.record
data Hypothesis = Hypothesis
  { hypRecord :: Record
  , kind :: Kind
  , semantics :: Absent
  }
  deriving (Eq, Show)
