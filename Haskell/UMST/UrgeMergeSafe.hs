-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# LANGUAGE CPP #-}
{-# LANGUAGE PackageImports #-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- Twin of Lean/Urge/MergeSafe.lean, Coq/UrgeMergeSafe.v and Agda/UrgeMergeSafe.agda:
-- federated history merge safety composed directly over UMST.Memory.MergeSafe without
-- duplicating the merge-safe predicate. Each theorem is checked SAFE by LiquidHaskell
-- when the cabal library liquid-twins builds.
module UMST.UrgeMergeSafe
  ( HistoryObject (..)
  , HistoryMergeRefusal (..)
  , HistoryMergeResult (..)
  , snapCommitId
  , toMemoryEntry
  , historyMergeSafePred
  , mergeHistoryAttempt
  , isHistoryMergeOk
  , mergeHistoryAttempt_ok
  , mergeHistoryAttempt_commit_err
  , mergeHistoryAttempt_theorem_err
  , historyMergeSafePred_iff
  , historyMergeSafe
  , historyMergeSafe_from_attempt
  ) where

import UMST.Memory.MergeSafe (MemoryEntry (..), mergeSafePred)
#ifdef LIQUID_TWINS
import "umst-formal" UMST.UrgeAdmitKleisli (HistorySnapshot (..))
#else
import UMST.UrgeAdmitKleisli (HistorySnapshot (..))
#endif

{-@ reflect snapCommitId @-}
snapCommitId :: HistorySnapshot -> Int
snapCommitId (HistorySnapshot c _) = c

{-@ data HistoryObject = HistoryObject { histSnapshot :: HistorySnapshot, histTheoremId :: String } @-}
data HistoryObject = HistoryObject
  { histSnapshot :: HistorySnapshot
  , histTheoremId :: String
  }
  deriving (Show)

{-@ reflect toMemoryEntry @-}
toMemoryEntry :: HistoryObject -> MemoryEntry
toMemoryEntry h = MemoryEntry (snapCommitId (histSnapshot h)) (histTheoremId h)

{-@ reflect historyMergeSafePred @-}
historyMergeSafePred :: HistoryObject -> HistoryObject -> Bool
historyMergeSafePred hA hB = mergeSafePred (toMemoryEntry hA) (toMemoryEntry hB)

data HistoryMergeRefusal
  = CommitMismatch
  | TheoremMismatch
  deriving (Eq, Show)

data HistoryMergeResult
  = HistoryMerged HistoryObject
  | HistoryMergeRefused HistoryMergeRefusal
  deriving (Show)

-- | Total pure history merge attempt; returns 'HistoryMerged' on match, 'HistoryMergeRefused' otherwise.
{-@ reflect mergeHistoryAttempt @-}
mergeHistoryAttempt :: HistoryObject -> HistoryObject -> HistoryMergeResult
mergeHistoryAttempt hA hB =
  if snapCommitId (histSnapshot hA) == snapCommitId (histSnapshot hB)
    then
      if histTheoremId hA == histTheoremId hB
        then HistoryMerged hA
        else HistoryMergeRefused TheoremMismatch
    else HistoryMergeRefused CommitMismatch

{-@ reflect isHistoryMergeOk @-}
isHistoryMergeOk :: HistoryMergeResult -> Bool
isHistoryMergeOk (HistoryMerged _) = True
isHistoryMergeOk (HistoryMergeRefused _) = False

{-@ mergeHistoryAttempt_ok
      :: hA:HistoryObject -> hB:HistoryObject
      -> {_:() | snapCommitId (histSnapshot hA) == snapCommitId (histSnapshot hB)}
      -> {_:() | histTheoremId hA == histTheoremId hB}
      -> { mergeHistoryAttempt hA hB == HistoryMerged hA } @-}
mergeHistoryAttempt_ok :: HistoryObject -> HistoryObject -> () -> () -> ()
mergeHistoryAttempt_ok _ _ _ _ = ()

{-@ mergeHistoryAttempt_commit_err
      :: hA:HistoryObject -> hB:HistoryObject
      -> {_:() | snapCommitId (histSnapshot hA) /= snapCommitId (histSnapshot hB)}
      -> { mergeHistoryAttempt hA hB == HistoryMergeRefused CommitMismatch } @-}
mergeHistoryAttempt_commit_err :: HistoryObject -> HistoryObject -> () -> ()
mergeHistoryAttempt_commit_err _ _ _ = ()

{-@ mergeHistoryAttempt_theorem_err
      :: hA:HistoryObject -> hB:HistoryObject
      -> {_:() | snapCommitId (histSnapshot hA) == snapCommitId (histSnapshot hB)}
      -> {_:() | histTheoremId hA /= histTheoremId hB}
      -> { mergeHistoryAttempt hA hB == HistoryMergeRefused TheoremMismatch } @-}
mergeHistoryAttempt_theorem_err :: HistoryObject -> HistoryObject -> () -> () -> ()
mergeHistoryAttempt_theorem_err _ _ _ _ = ()

{-@ historyMergeSafePred_iff
      :: hA:HistoryObject -> hB:HistoryObject
      -> { historyMergeSafePred hA hB <=> isHistoryMergeOk (mergeHistoryAttempt hA hB) } @-}
historyMergeSafePred_iff :: HistoryObject -> HistoryObject -> ()
historyMergeSafePred_iff hA hB =
  if snapCommitId (histSnapshot hA) == snapCommitId (histSnapshot hB)
    then if histTheoremId hA == histTheoremId hB then () else ()
    else ()

{-@ historyMergeSafe
      :: hA:HistoryObject -> hB:HistoryObject -> t:String
      -> {_:() | snapCommitId (histSnapshot hA) == snapCommitId (histSnapshot hB)}
      -> {_:() | histTheoremId hA == t && histTheoremId hB == t}
      -> ()
      -> { historyMergeSafePred hA hB } @-}
historyMergeSafe :: HistoryObject -> HistoryObject -> String -> () -> () -> () -> ()
historyMergeSafe _ _ _ _ _ _ = ()

{-@ historyMergeSafe_from_attempt
      :: hA:HistoryObject -> hB:HistoryObject
      -> {_:() | isHistoryMergeOk (mergeHistoryAttempt hA hB)}
      -> { historyMergeSafePred hA hB } @-}
historyMergeSafe_from_attempt :: HistoryObject -> HistoryObject -> () -> ()
historyMergeSafe_from_attempt hA hB _ =
  if snapCommitId (histSnapshot hA) == snapCommitId (histSnapshot hB)
    then if histTheoremId hA == histTheoremId hB then () else ()
    else ()
