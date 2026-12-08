-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- UMST-Formal: Memory/MergeSafe.agda
--
-- Twin of Lean/Memory/MergeSafe.lean and Coq/Memory/MergeSafe.v:
-- federated merge-safety predicate (equal canonical content id and equal
-- theorem id) and total pure merge with typed refusals on content-id and
-- theorem-id mismatch. Checked under --safe with zero postulates.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Memory.MergeSafe where

open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ)
open import Data.Nat.Properties as NatProp using ()
open import Data.Product using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.String using (String)
open import Data.String.Properties as StrProp using ()
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤)
open import Function using (_⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans)
open import Relation.Nullary using (yes; no)

record MemoryEntry : Set where
  constructor mkMemoryEntry
  field
    memoryId  : ℕ
    theoremId : String

open MemoryEntry public

record MergeSafePred (eA eB : MemoryEntry) : Set where
  constructor mkMergeSafePred
  field
    eqMemoryId  : memoryId eA ≡ memoryId eB
    eqTheoremId : theoremId eA ≡ theoremId eB

open MergeSafePred public

mergeSafePred-intro : ∀ {eA eB} →
  memoryId eA ≡ memoryId eB →
  theoremId eA ≡ theoremId eB →
  MergeSafePred eA eB
mergeSafePred-intro hid hth = mkMergeSafePred hid hth

merge-safe : ∀ (eA eB : MemoryEntry) (t : String) →
  memoryId eA ≡ memoryId eB →
  (theoremId eA ≡ t × theoremId eB ≡ t) →
  ⊤ →
  MergeSafePred eA eB
merge-safe eA eB t hid (hA , hB) _ =
  mergeSafePred-intro hid (trans hA (sym hB))

data MergeRefusal : Set where
  contentIdMismatch theoremIdMismatch : MergeRefusal

mergeEntries : MemoryEntry → MemoryEntry → MemoryEntry ⊎ MergeRefusal
mergeEntries eA eB with memoryId eA NatProp.≟ memoryId eB
... | no  _   = inj₂ contentIdMismatch
... | yes _ with theoremId eA StrProp.≟ theoremId eB
...   | yes _ = inj₁ eA
...   | no  _ = inj₂ theoremIdMismatch

merge-ok : ∀ (eA eB : MemoryEntry) →
  memoryId eA ≡ memoryId eB →
  theoremId eA ≡ theoremId eB →
  mergeEntries eA eB ≡ inj₁ eA
merge-ok eA eB hid hth with memoryId eA NatProp.≟ memoryId eB
... | no ¬hid = ⊥-elim (¬hid hid)
... | yes _ with theoremId eA StrProp.≟ theoremId eB
...   | yes _    = refl
...   | no  ¬hth = ⊥-elim (¬hth hth)

merge-refuses-content-mismatch : ∀ (eA eB : MemoryEntry) →
  memoryId eA ≢ memoryId eB →
  mergeEntries eA eB ≡ inj₂ contentIdMismatch
merge-refuses-content-mismatch eA eB ¬hid with memoryId eA NatProp.≟ memoryId eB
... | yes hid = ⊥-elim (¬hid hid)
... | no  _   = refl

merge-refuses-theorem-mismatch : ∀ (eA eB : MemoryEntry) →
  memoryId eA ≡ memoryId eB →
  theoremId eA ≢ theoremId eB →
  mergeEntries eA eB ≡ inj₂ theoremIdMismatch
merge-refuses-theorem-mismatch eA eB hid ¬hth with memoryId eA NatProp.≟ memoryId eB
... | no ¬hid = ⊥-elim (¬hid hid)
... | yes _ with theoremId eA StrProp.≟ theoremId eB
...   | yes hth = ⊥-elim (¬hth hth)
...   | no  _   = refl

mergeSafePred-iff : ∀ (eA eB : MemoryEntry) →
  MergeSafePred eA eB ⇔ ∃ (λ e → mergeEntries eA eB ≡ inj₁ e)
mergeSafePred-iff eA eB = mk⇔ forward backward
  where
  forward : MergeSafePred eA eB → ∃ (λ e → mergeEntries eA eB ≡ inj₁ e)
  forward (mkMergeSafePred hid hth) = eA , merge-ok eA eB hid hth

  backward : ∃ (λ e → mergeEntries eA eB ≡ inj₁ e) → MergeSafePred eA eB
  backward (_ , hok) with memoryId eA NatProp.≟ memoryId eB
  ... | no  _   with () ← hok
  ... | yes hid with theoremId eA StrProp.≟ theoremId eB
  ...   | no  _   with () ← hok
  ...   | yes hth = mkMergeSafePred hid hth
