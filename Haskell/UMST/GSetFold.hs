-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- |
-- Twin of Lean/GSetFold.lean, Coq/GSetFold.v and Agda/GSetFold.agda: the append-only fold of the Live Board's
-- ledger rows is a grow-only set. A row names its id and the ids it references; the state is the sorted list of
-- its distinct rows, so equal sets are equal lists. test/GSetFoldProps.hs decides the four laws on random rows.
module UMST.GSetFold
  ( Row
  , State
  , insertRow
  , foldRows
  , joinState
  , ids
  , pending
  , isPermutationOf
  ) where

import Data.List (insert, sort)

-- | A ledger row: its id and the ids of the rows it references.
type Row = (Int, [Int])

-- | The state of a ledger: the sorted list of its distinct rows.
type State = [Row]

-- | Append one row (the only operation of the fold).
insertRow :: State -> Row -> State
insertRow s r
  | r `elem` s = s
  | otherwise = insert r s

-- | The fold of a list of rows: the left fold of 'insertRow' from the empty set.
foldRows :: [Row] -> State
foldRows = foldl insertRow []

-- | The union of two states.
joinState :: State -> State -> State
joinState s t = foldl insertRow s t

-- | The ids a state holds.
ids :: State -> [Int]
ids s = sort (map fst s)

-- | The references of a state whose target row is absent, sorted and distinct.
pending :: State -> [Int]
pending s = foldl (\acc t -> if t `elem` acc then acc else insert t acc) [] [t | (_, rs) <- s, t <- rs, t `notElem` map fst s]

-- | Whether the second list is a reordering of the first.
isPermutationOf :: [Row] -> [Row] -> Bool
isPermutationOf xs ys = sort xs == sort ys
