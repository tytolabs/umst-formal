-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- |
-- Twin of Lean/EvidenceFormMeet.lean: the meet of the charter's seven evidence forms.
module UMST.EvidenceFormMeet
  ( EvidenceForm (..)
  , rank
  , meet
  , meet_idempotent
  , meet_commutative
  , meet_associative
  , allForms
  ) where

data EvidenceForm
  = Derived
  | Bounded
  | Measured
  | Cited
  | Policy
  | Definition
  | Absent
  deriving (Eq, Show, Enum, Bounded)

rank :: EvidenceForm -> Int
rank Absent = 0
rank Definition = 1
rank Policy = 2
rank Cited = 3
rank Measured = 4
rank Bounded = 5
rank Derived = 6

meet :: EvidenceForm -> EvidenceForm -> EvidenceForm
meet a b =
  if rank a <= rank b then a else b

allForms :: [EvidenceForm]
allForms = [minBound .. maxBound]

meet_idempotent :: EvidenceForm -> Bool
meet_idempotent f = meet f f == f

meet_commutative :: EvidenceForm -> EvidenceForm -> Bool
meet_commutative a b = meet a b == meet b a

meet_associative :: EvidenceForm -> EvidenceForm -> EvidenceForm -> Bool
meet_associative a b c = meet (meet a b) c == meet a (meet b c)
