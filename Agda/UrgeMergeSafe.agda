-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- UMST-Formal: UrgeMergeSafe.agda
--
-- Twin of Lean/Urge/MergeSafe.lean and Coq/UrgeMergeSafe.v:
-- federated history merge safety composed over Memory.MergeSafe without
-- duplicating the merge-safe predicate. Checked under --safe.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module UrgeMergeSafe where

open import Data.Empty using (⊥-elim)
open import Data.Nat.Properties as NatProp using ()
open import Data.Product using (_×_; _,_; ∃; proj₂)
open import Data.String using (String)
open import Data.String.Properties as StrProp using ()
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤)
open import Function using (_⇔_; mk⇔; Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Relation.Nullary using (yes; no)

open import Memory.MergeSafe using (MemoryEntry; mkMemoryEntry; MergeSafePred; mkMergeSafePred; merge-safe)
open import UrgeAdmitKleisli using (HistorySnapshot)
open HistorySnapshot

record HistoryObject : Set where
  constructor mkHistoryObject
  field
    snapshot      : HistorySnapshot
    histTheoremId : String

open HistoryObject public

toMemoryEntry : HistoryObject → MemoryEntry
toMemoryEntry h = mkMemoryEntry (commitId (snapshot h)) (histTheoremId h)

HistoryMergeSafePred : HistoryObject → HistoryObject → Set
HistoryMergeSafePred hA hB = MergeSafePred (toMemoryEntry hA) (toMemoryEntry hB)

data HistoryMergeRefusal : Set where
  commitMismatch theoremMismatch : HistoryMergeRefusal

mergeHistoryAttempt : HistoryObject → HistoryObject → HistoryObject ⊎ HistoryMergeRefusal
mergeHistoryAttempt hA hB with commitId (snapshot hA) NatProp.≟ commitId (snapshot hB)
... | no  _   = inj₂ commitMismatch
... | yes _ with histTheoremId hA StrProp.≟ histTheoremId hB
...   | yes _ = inj₁ hA
...   | no  _ = inj₂ theoremMismatch

mergeHistoryAttempt-ok : ∀ (hA hB : HistoryObject) →
  commitId (snapshot hA) ≡ commitId (snapshot hB) →
  histTheoremId hA ≡ histTheoremId hB →
  mergeHistoryAttempt hA hB ≡ inj₁ hA
mergeHistoryAttempt-ok hA hB hid hth with commitId (snapshot hA) NatProp.≟ commitId (snapshot hB)
... | no ¬hid = ⊥-elim (¬hid hid)
... | yes _ with histTheoremId hA StrProp.≟ histTheoremId hB
...   | yes _    = refl
...   | no  ¬hth = ⊥-elim (¬hth hth)

mergeHistoryAttempt-commit-err : ∀ (hA hB : HistoryObject) →
  commitId (snapshot hA) ≢ commitId (snapshot hB) →
  mergeHistoryAttempt hA hB ≡ inj₂ commitMismatch
mergeHistoryAttempt-commit-err hA hB ¬hid with commitId (snapshot hA) NatProp.≟ commitId (snapshot hB)
... | yes hid = ⊥-elim (¬hid hid)
... | no  _   = refl

mergeHistoryAttempt-theorem-err : ∀ (hA hB : HistoryObject) →
  commitId (snapshot hA) ≡ commitId (snapshot hB) →
  histTheoremId hA ≢ histTheoremId hB →
  mergeHistoryAttempt hA hB ≡ inj₂ theoremMismatch
mergeHistoryAttempt-theorem-err hA hB hid ¬hth with commitId (snapshot hA) NatProp.≟ commitId (snapshot hB)
... | no ¬hid = ⊥-elim (¬hid hid)
... | yes _ with histTheoremId hA StrProp.≟ histTheoremId hB
...   | yes hth = ⊥-elim (¬hth hth)
...   | no  _   = refl

historyMergeSafePred-iff : ∀ (hA hB : HistoryObject) →
  HistoryMergeSafePred hA hB ⇔ ∃ (λ h → mergeHistoryAttempt hA hB ≡ inj₁ h)
historyMergeSafePred-iff hA hB = mk⇔ forward backward
  where
  forward : HistoryMergeSafePred hA hB → ∃ (λ h → mergeHistoryAttempt hA hB ≡ inj₁ h)
  forward (mkMergeSafePred hid hth) = hA , mergeHistoryAttempt-ok hA hB hid hth

  backward : ∃ (λ h → mergeHistoryAttempt hA hB ≡ inj₁ h) → HistoryMergeSafePred hA hB
  backward (_ , hok) with commitId (snapshot hA) NatProp.≟ commitId (snapshot hB)
  ... | no  _   with () ← hok
  ... | yes hid with histTheoremId hA StrProp.≟ histTheoremId hB
  ...   | no  _   with () ← hok
  ...   | yes hth = mkMergeSafePred hid hth

historyMergeSafe : ∀ (hA hB : HistoryObject) (t : String) →
  commitId (snapshot hA) ≡ commitId (snapshot hB) →
  (histTheoremId hA ≡ t × histTheoremId hB ≡ t) →
  ⊤ →
  HistoryMergeSafePred hA hB
historyMergeSafe hA hB t hid hthm hreg =
  merge-safe (toMemoryEntry hA) (toMemoryEntry hB) t hid hthm hreg

historyMergeSafe-from-attempt : ∀ (hA hB : HistoryObject) →
  mergeHistoryAttempt hA hB ≡ inj₁ hA →
  HistoryMergeSafePred hA hB
historyMergeSafe-from-attempt hA hB hok =
  Equivalence.from (historyMergeSafePred-iff hA hB) (hA , hok)
