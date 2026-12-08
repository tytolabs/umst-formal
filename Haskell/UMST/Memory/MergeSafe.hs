-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- Twin of Lean/Memory/MergeSafe.lean, Coq/Memory/MergeSafe.v and Agda/Memory/MergeSafe.agda:
-- federated merge-safety predicate (equal canonical content id and equal theorem id) and
-- total pure merge with typed refusals on content-id and theorem-id mismatch. Each theorem is
-- checked SAFE by LiquidHaskell when the cabal library liquid-twins builds.
module UMST.Memory.MergeSafe
  ( MemoryEntry (..)
  , MergeRefusal (..)
  , mergeSafePred
  , mergeEntries
  , isMergedOk
  , mergeSafePred_intro
  , mergeSafe
  , merge_ok
  , merge_refuses_content_mismatch
  , merge_refuses_theorem_mismatch
  , mergeSafePred_iff
  ) where

{-@ data MemoryEntry = MemoryEntry { memoryId :: Int, theoremId :: String } @-}
data MemoryEntry = MemoryEntry
  { memoryId :: Int
  , theoremId :: String
  }
  deriving (Eq, Show)

data MergeRefusal
  = ContentIdMismatch
  | TheoremIdMismatch
  deriving (Eq, Show)

-- | Merge-safe predicate (decided Prop twin of Lean's mergeSafePred).
{-@ reflect mergeSafePred @-}
mergeSafePred :: MemoryEntry -> MemoryEntry -> Bool
mergeSafePred eA eB = memoryId eA == memoryId eB && theoremId eA == theoremId eB

-- | Total pure merge: 'Right' on matching content and theorem ids, 'Left' with typed refusal otherwise.
{-@ reflect mergeEntries @-}
mergeEntries :: MemoryEntry -> MemoryEntry -> Either MergeRefusal MemoryEntry
mergeEntries eA eB =
  if memoryId eA == memoryId eB
    then
      if theoremId eA == theoremId eB
        then Right eA
        else Left TheoremIdMismatch
    else Left ContentIdMismatch

{-@ reflect isMergedOk @-}
isMergedOk :: Either MergeRefusal MemoryEntry -> Bool
isMergedOk (Right _) = True
isMergedOk (Left _) = False

{-@ mergeSafePred_intro
      :: eA:MemoryEntry -> eB:MemoryEntry
      -> {_:() | memoryId eA == memoryId eB}
      -> {_:() | theoremId eA == theoremId eB}
      -> { mergeSafePred eA eB } @-}
mergeSafePred_intro :: MemoryEntry -> MemoryEntry -> () -> () -> ()
mergeSafePred_intro _ _ _ _ = ()

{-@ mergeSafe
      :: eA:MemoryEntry -> eB:MemoryEntry -> t:String
      -> {_:() | memoryId eA == memoryId eB}
      -> {_:() | theoremId eA == t && theoremId eB == t}
      -> ()
      -> { mergeSafePred eA eB } @-}
mergeSafe :: MemoryEntry -> MemoryEntry -> String -> () -> () -> () -> ()
mergeSafe _ _ _ _ _ _ = ()

{-@ merge_ok
      :: eA:MemoryEntry -> eB:MemoryEntry
      -> {_:() | memoryId eA == memoryId eB}
      -> {_:() | theoremId eA == theoremId eB}
      -> { mergeEntries eA eB == Right eA } @-}
merge_ok :: MemoryEntry -> MemoryEntry -> () -> () -> ()
merge_ok _ _ _ _ = ()

{-@ merge_refuses_content_mismatch
      :: eA:MemoryEntry -> eB:MemoryEntry
      -> {_:() | memoryId eA /= memoryId eB}
      -> { mergeEntries eA eB == Left ContentIdMismatch } @-}
merge_refuses_content_mismatch :: MemoryEntry -> MemoryEntry -> () -> ()
merge_refuses_content_mismatch _ _ _ = ()

{-@ merge_refuses_theorem_mismatch
      :: eA:MemoryEntry -> eB:MemoryEntry
      -> {_:() | memoryId eA == memoryId eB}
      -> {_:() | theoremId eA /= theoremId eB}
      -> { mergeEntries eA eB == Left TheoremIdMismatch } @-}
merge_refuses_theorem_mismatch :: MemoryEntry -> MemoryEntry -> () -> () -> ()
merge_refuses_theorem_mismatch _ _ _ _ = ()

{-@ mergeSafePred_iff
      :: eA:MemoryEntry -> eB:MemoryEntry
      -> { mergeSafePred eA eB <=> isMergedOk (mergeEntries eA eB) } @-}
mergeSafePred_iff :: MemoryEntry -> MemoryEntry -> ()
mergeSafePred_iff eA eB =
  if memoryId eA == memoryId eB
    then if theoremId eA == theoremId eB then () else ()
    else ()
