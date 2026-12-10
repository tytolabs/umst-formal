-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --safe #-}

-- | Constructive Agda twin of Lean/UrgeGateBeforeSync.lean (all 14 items).
module UrgeGateBeforeSync where

open import Data.Bool using (Bool; true; false)
open import Data.Nat using (ℕ; zero; suc; _≤_; z≤n; s≤s)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)

record MemoryEntry : Set where
  constructor mkME
  field
    memoryId  : ℕ
    theoremId : ℕ

record HistorySyncTick : Set where
  constructor mkTick
  field
    priorHead   : ℕ
    postHead    : ℕ
    priorProv   : ℕ
    postProv    : ℕ
    localEntry  : MemoryEntry
    remoteEntry : MemoryEntry

lebNat : ℕ → ℕ → Bool
lebNat zero    _       = true
lebNat (suc _) zero    = false
lebNat (suc m) (suc n) = lebNat m n

leb-sound : ∀ {m n} → lebNat m n ≡ true → m ≤ n
leb-sound {zero}  {_}     _ = z≤n
leb-sound {suc m} {suc n} h = s≤s (leb-sound h)

leb-complete : ∀ {m n} → m ≤ n → lebNat m n ≡ true
leb-complete z≤n       = refl
leb-complete (s≤s h)   = leb-complete h

-- Predicate 1: tickGateAdmissible
tickGateAdmissible : HistorySyncTick → Set
tickGateAdmissible h = HistorySyncTick.priorHead h ≤ HistorySyncTick.postHead h

gateCheckBeforeSync : HistorySyncTick → Bool
gateCheckBeforeSync h = lebNat (HistorySyncTick.priorHead h) (HistorySyncTick.postHead h)

gateCheckBeforeSync-sound : ∀ h → gateCheckBeforeSync h ≡ true → tickGateAdmissible h
gateCheckBeforeSync-sound _ = leb-sound

gateCheckBeforeSync-complete : ∀ h → tickGateAdmissible h → gateCheckBeforeSync h ≡ true
gateCheckBeforeSync-complete _ = leb-complete

gateCheckBeforeSync-iff : ∀ h →
  (gateCheckBeforeSync h ≡ true → tickGateAdmissible h) ×
  (tickGateAdmissible h → gateCheckBeforeSync h ≡ true)
gateCheckBeforeSync-iff h = gateCheckBeforeSync-sound h , gateCheckBeforeSync-complete h

-- Predicate 2: mergeSafeTick
mergeSafeTick : HistorySyncTick → Set
mergeSafeTick h =
  (MemoryEntry.memoryId (HistorySyncTick.localEntry h) ≡ MemoryEntry.memoryId (HistorySyncTick.remoteEntry h)) ×
  (MemoryEntry.theoremId (HistorySyncTick.localEntry h) ≡ MemoryEntry.theoremId (HistorySyncTick.remoteEntry h))

mergeSafeTick-intro : ∀ h →
  MemoryEntry.memoryId (HistorySyncTick.localEntry h) ≡ MemoryEntry.memoryId (HistorySyncTick.remoteEntry h) →
  MemoryEntry.theoremId (HistorySyncTick.localEntry h) ≡ MemoryEntry.theoremId (HistorySyncTick.remoteEntry h) →
  mergeSafeTick h
mergeSafeTick-intro _ hid hth = hid , hth

mergeSafeTick-from-mergeSafe : ∀ h t →
  MemoryEntry.memoryId (HistorySyncTick.localEntry h) ≡ MemoryEntry.memoryId (HistorySyncTick.remoteEntry h) →
  (MemoryEntry.theoremId (HistorySyncTick.localEntry h) ≡ t ×
   MemoryEntry.theoremId (HistorySyncTick.remoteEntry h) ≡ t) →
  mergeSafeTick h
mergeSafeTick-from-mergeSafe _ _ hid (h1 , h2) = hid , trans h1 (sym h2)

-- Predicate 3: excitementPreservesProvenance
excitementPreservesProvenance : HistorySyncTick → Set
excitementPreservesProvenance h = HistorySyncTick.priorProv h ≡ HistorySyncTick.postProv h

-- Predicate 4: admit
admit : HistorySyncTick → Set
admit h = (gateCheckBeforeSync h ≡ true) × (mergeSafeTick h × excitementPreservesProvenance h)

admit-intro : ∀ h → gateCheckBeforeSync h ≡ true → mergeSafeTick h → excitementPreservesProvenance h → admit h
admit-intro _ hg hm hp = hg , (hm , hp)

admit-gate : ∀ h → admit h → gateCheckBeforeSync h ≡ true
admit-gate _ = proj₁

admit-mergeSafe : ∀ h → admit h → mergeSafeTick h
admit-mergeSafe _ ha = proj₁ (proj₂ ha)

admit-excitementPreservesProvenance : ∀ h → admit h → excitementPreservesProvenance h
admit-excitementPreservesProvenance _ ha = proj₂ (proj₂ ha)

admit-decomposed : ∀ h → tickGateAdmissible h → mergeSafeTick h → excitementPreservesProvenance h → admit h
admit-decomposed h hg hm hp = admit-intro h (gateCheckBeforeSync-complete h hg) hm hp
