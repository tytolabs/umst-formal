-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- | QuickCheck property suite for UMST.Memory.MergeSafe (twin of Lean/Memory/MergeSafe.lean,
-- Coq/Memory/MergeSafe.v, Agda/Memory/MergeSafe.agda), including planted-fault checks that verify
-- a silent content-only or theorem-only merge is falsified.
module MergeSafeProps
  ( prop_merge_safe_pred_iff
  , prop_merge_refuses_content_mismatch
  , prop_merge_refuses_theorem_mismatch
  , prop_planted_content_only_falsified
  , main
  ) where

import System.Exit (exitFailure, exitSuccess)
import Test.QuickCheck

import UMST.Memory.MergeSafe

genTheoremId :: Gen String
genTheoremId = elements ["second_law.landauer_bound_si", "hilbert2.locality", "memory.merge_safe_pred_iff", "gset_fold.mem_fold"]

genEntry :: Gen MemoryEntry
genEntry = MemoryEntry <$> choose (0, 32) <*> genTheoremId

-- | mergeSafePred holds iff mergeEntries returns Right.
prop_merge_safe_pred_iff :: Property
prop_merge_safe_pred_iff =
  forAll genEntry $ \a ->
  forAll genEntry $ \b ->
    mergeSafePred a b == isMergedOk (mergeEntries a b)

-- | Distinct content ids always refuse with ContentIdMismatch, even when theorem ids agree.
prop_merge_refuses_content_mismatch :: Property
prop_merge_refuses_content_mismatch =
  forAll genEntry $ \a ->
  forAll (genEntry `suchThat` (\b -> memoryId b /= memoryId a)) $ \b ->
    mergeEntries a b == Left ContentIdMismatch

-- | Equal content ids with distinct theorem ids always refuse with TheoremIdMismatch.
prop_merge_refuses_theorem_mismatch :: Property
prop_merge_refuses_theorem_mismatch =
  forAll genEntry $ \a ->
  forAll (genTheoremId `suchThat` (/= theoremId a)) $ \t2 ->
    let b = MemoryEntry (memoryId a) t2
    in mergeEntries a b == Left TheoremIdMismatch

-- | Planted fault: a defective merge checking content id alone diverges from mergeSafePred on distinct theorem ids.
plantedContentOnlyMerge :: MemoryEntry -> MemoryEntry -> Either MergeRefusal MemoryEntry
plantedContentOnlyMerge a b =
  if memoryId a == memoryId b then Right a else Left ContentIdMismatch

prop_planted_content_only_falsified :: Property
prop_planted_content_only_falsified =
  let a = MemoryEntry 7 "second_law.landauer_bound_si"
      b = MemoryEntry 7 "hilbert2.locality"
  in property (isMergedOk (plantedContentOnlyMerge a b) /= mergeSafePred a b)

main :: IO ()
main = do
  results <- mapM (quickCheckWithResult stdArgs { maxSuccess = 500 })
    [ prop_merge_safe_pred_iff
    , prop_merge_refuses_content_mismatch
    , prop_merge_refuses_theorem_mismatch
    , prop_planted_content_only_falsified
    ]
  if all isSuccess results then exitSuccess else exitFailure
