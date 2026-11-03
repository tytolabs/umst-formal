-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- Twin of Lean/EvidenceFormMeet.lean: the meet of the charter's seven evidence forms. Each law is a LiquidHaskell
-- proof (checked when the cabal library liquid-twins builds), over the reflected rank and meet.
module UMST.EvidenceFormMeet
  ( EvidenceForm (..)
  , rank
  , meet
  , meet_idempotent
  , meet_commutative
  , meet_associative
  , rank_injective
  , bounded_below_derived
  , bounded_above_cited
  , bounded_above_measured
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

-- | Height in the evidence lattice: weaker forms have smaller rank.
{-@ reflect rank @-}
rank :: EvidenceForm -> Int
rank Absent = 0
rank Definition = 1
rank Policy = 2
rank Cited = 3
rank Measured = 4
rank Bounded = 5
rank Derived = 6

-- | The meet (greatest lower bound): the weaker of the two forms.
{-@ reflect meet @-}
meet :: EvidenceForm -> EvidenceForm -> EvidenceForm
meet a b =
  if rank a <= rank b then a else b

-- | Every form, in declaration order.
allForms :: [EvidenceForm]
allForms = [minBound .. maxBound]

-- | evidence_form.meet_idempotent.
{-@ meet_idempotent :: f:EvidenceForm -> { meet f f == f } @-}
meet_idempotent :: EvidenceForm -> ()
meet_idempotent _ = ()

-- | evidence_form.meet_commutative: equal ranks name equal forms, so the tie case agrees.
{-@ meet_commutative :: a:EvidenceForm -> b:EvidenceForm -> { meet a b == meet b a } @-}
meet_commutative :: EvidenceForm -> EvidenceForm -> ()
meet_commutative a b
  | rank a < rank b = ()
  | rank b < rank a = ()
  | otherwise = rank_injective a b

-- | evidence_form.meet_associative.
{-@ meet_associative :: a:EvidenceForm -> b:EvidenceForm -> c:EvidenceForm
      -> { meet (meet a b) c == meet a (meet b c) } @-}
meet_associative :: EvidenceForm -> EvidenceForm -> EvidenceForm -> ()
meet_associative a b c
  | rank a <= rank b, rank b <= rank c = ()
  | rank a <= rank b = ()
  | rank b <= rank c = ()
  | otherwise = ()

-- | The rank is injective.
{-@ rank_injective :: a:EvidenceForm -> b:EvidenceForm -> { rank a == rank b => a == b } @-}
rank_injective :: EvidenceForm -> EvidenceForm -> ()
rank_injective a b = case a of
  Derived -> byRank b
  Bounded -> byRank b
  Measured -> byRank b
  Cited -> byRank b
  Policy -> byRank b
  Definition -> byRank b
  Absent -> byRank b

{-@ byRank :: b:EvidenceForm -> { (rank b == 0 => b == Absent) && (rank b == 1 => b == Definition)
      && (rank b == 2 => b == Policy) && (rank b == 3 => b == Cited) && (rank b == 4 => b == Measured)
      && (rank b == 5 => b == Bounded) && (rank b == 6 => b == Derived) } @-}
byRank :: EvidenceForm -> ()
byRank Derived = ()
byRank Bounded = ()
byRank Measured = ()
byRank Cited = ()
byRank Policy = ()
byRank Definition = ()
byRank Absent = ()

-- | Bounded sits below Derived and above Cited and Measured.
{-@ bounded_below_derived :: { rank Bounded < rank Derived } @-}
bounded_below_derived :: ()
bounded_below_derived = ()

{-@ bounded_above_cited :: { rank Cited < rank Bounded } @-}
bounded_above_cited :: ()
bounded_above_cited = ()

{-@ bounded_above_measured :: { rank Measured < rank Bounded } @-}
bounded_above_measured :: ()
bounded_above_measured = ()
