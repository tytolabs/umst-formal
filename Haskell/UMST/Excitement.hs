-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: MIT
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- Selection under cost, twin of Lean/Excitement.lean, Coq/Excitement.v and Agda/Excitement.agda: selection returns
-- the evidence-tagged candidate of least global free energy (ties by id) when it lowers the source's free energy, and
-- a residue otherwise. Exact over 'Rational'; the joint free energy is a parameter. Candidates are moves the gate
-- admits (Haskell carries no proof; the test suite generates admitted moves).
module UMST.Excitement
  ( Residue (..)
  , Cand (..)
  , candEnergy
  , pickMin
  , taggedOf
  , anyUntagged
  , foldPick
  , select
  ) where

import Data.Ratio (Ratio)

-- The rationals are the reals of the solver (UMST.Web); candEnergy is reflected so that the refinement proofs of
-- the modules over selection (UMST.UrgeExactRatFreeEnergy) read its definition.
{-@ embed Ratio * as real @-}

-- | Why selection returns no candidate.
data Residue
  = NoCandidates
  | AllInadmissible
  | AllExcludedByCBF
  | AllExcludedByDEC
  | UntaggedConstant
  | NoStrictImprovement
  deriving (Eq, Show)

-- | A candidate move: its id, target, ledger total and whether it carries evidence.
{-@ data Cand s = Cand {cid :: Int, tgt :: s, ledger :: Rational, evidenceTagged :: Bool} @-}
data Cand s = Cand { cid :: Int, tgt :: s, ledger :: Ratio Integer, evidenceTagged :: Bool }
  deriving (Show)

{-@ reflect candEnergy @-}
candEnergy :: (s -> Rational) -> Cand s -> Rational
candEnergy energy c = energy (tgt c) + ledger c

{-@ reflect pickMin @-}
pickMin :: (s -> Rational) -> Maybe (Cand s) -> Cand s -> Maybe (Cand s)
pickMin _ Nothing c = Just c
pickMin energy (Just b) c =
  if candEnergy energy c < candEnergy energy b
    then Just c
    else
      if candEnergy energy b < candEnergy energy c
        then Just b
        else if cid c < cid b then Just c else Just b

-- | The evidence-tagged candidates, in order (Prelude filter, written by recursion so the refinement proofs read it).
{-@ reflect taggedOf @-}
taggedOf :: [Cand s] -> [Cand s]
taggedOf [] = []
taggedOf (c : cs) = if evidenceTagged c then c : taggedOf cs else taggedOf cs

-- | Whether some candidate carries no evidence tag.
{-@ reflect anyUntagged @-}
anyUntagged :: [Cand s] -> Bool
anyUntagged [] = False
anyUntagged (c : cs) = not (evidenceTagged c) || anyUntagged cs

-- | The left fold of 'pickMin' over the candidates.
{-@ reflect foldPick @-}
foldPick :: (s -> Rational) -> Maybe (Cand s) -> [Cand s] -> Maybe (Cand s)
foldPick _ acc [] = acc
foldPick energy acc (c : cs) = foldPick energy (pickMin energy acc c) cs

-- | 'Left' is the selected candidate (Lean's @Sum.inl@), 'Right' the residue.
{-@ reflect select @-}
select :: (s -> Rational) -> s -> [Cand s] -> Either (Cand s) Residue
select _ _ [] = Right NoCandidates
select energy src cands = case taggedOf cands of
  [] -> Right (if anyUntagged cands then AllInadmissible else UntaggedConstant)
  tagged -> case foldPick energy Nothing tagged of
    Nothing -> Right AllInadmissible
    Just c -> if candEnergy energy c < energy src then Left c else Right NoStrictImprovement
