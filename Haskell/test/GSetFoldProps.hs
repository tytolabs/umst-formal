-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- |
-- Properties of "UMST.GSetFold": the four laws of the grow-only set fold, decided on random ledger rows.
module GSetFoldProps
  ( prop_fold_order_free
  , prop_fold_preserves_validity
  , prop_pending_resolves_monotone
  , prop_fold_append_join
  , gsetFoldProps
  ) where

import Test.QuickCheck
import UMST.GSetFold

-- | Rows over ids 0..7 with up to three references, so that duplicates and dangling references are common.
genRow :: Gen Row
genRow = (,) <$> choose (0, 7) <*> listOf (choose (0, 9))

-- | Twin of fold_order_free.
prop_fold_order_free :: Property
prop_fold_order_free = forAll (listOf genRow) $ \xs -> forAll (shuffle xs) $ \ys ->
  isPermutationOf xs ys && foldRows xs == foldRows ys

-- | Twin of fold_preserves_validity: a row is valid when it does not reference its own id.
prop_fold_preserves_validity :: Property
prop_fold_preserves_validity = forAll (listOf genRow) $ \rows ->
  let valid (i, rs) = i `notElem` rs
      xs = filter valid rows
  in all valid (foldRows xs)

-- | Twin of pending_resolves_monotone: a target that has arrived is not pending in any larger state, and the pending
-- set of a fold is the same for every order of the rows.
prop_pending_resolves_monotone :: Property
prop_pending_resolves_monotone = forAll (listOf genRow) $ \xs -> forAll (listOf genRow) $ \extra ->
  forAll (shuffle xs) $ \ys ->
    let s = foldRows xs
        s' = foldRows (xs ++ extra)
    in all (`notElem` pending s') (ids s)
         && pending (foldRows ys) == pending s
         && all (`elem` map fst s') (ids s)

-- | Twin of fold_append_join: the fold is a monoid homomorphism from lists under append to states under union.
prop_fold_append_join :: Property
prop_fold_append_join = forAll (listOf genRow) $ \xs -> forAll (listOf genRow) $ \ys ->
  foldRows (xs ++ ys) == joinState (foldRows xs) (foldRows ys) && foldRows [] == []

gsetFoldProps :: [(String, Property)]
gsetFoldProps =
  [ ("prop_fold_order_free", prop_fold_order_free)
  , ("prop_fold_preserves_validity", prop_fold_preserves_validity)
  , ("prop_pending_resolves_monotone", prop_pending_resolves_monotone)
  , ("prop_fold_append_join", prop_fold_append_join)
  ]
