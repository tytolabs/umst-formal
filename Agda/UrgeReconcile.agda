-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --safe #-}

module UrgeReconcile where

open import Data.Nat using (ℕ)
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Product using (∃; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Relation.Nullary using (¬_)

record Head : Set where
  constructor mkHead
  field
    id     : ℕ
    digest : ℕ

record StateSummary : Set where
  constructor mkStateSummary
  field
    heads : List Head

advertises : StateSummary → ℕ → Set
advertises s hid = ∃ λ h → (h ∈ StateSummary.heads s) × (Head.id h ≡ hid)

digestsAgree : StateSummary → StateSummary → ℕ → Set
digestsAgree left right hid =
  (hL : Head) → hL ∈ StateSummary.heads left →
  (hR : Head) → hR ∈ StateSummary.heads right →
  Head.id hL ≡ hid → Head.id hR ≡ hid → Head.digest hL ≡ Head.digest hR

inUnion : StateSummary → StateSummary → ℕ → Set
inUnion left right hid = advertises left hid ⊎ advertises right hid

unionPreserving : StateSummary → StateSummary → Set
unionPreserving left right =
  ((hid : ℕ) → advertises left hid → inUnion left right hid)
  × ((hid : ℕ) → advertises right hid → inUnion left right hid)

unionPreserving_trivial : (left right : StateSummary) → unionPreserving left right
unionPreserving_trivial _ _ = (λ _ h → inj₁ h) , (λ _ h → inj₂ h)

contentConflict : StateSummary → StateSummary → ℕ → Set
contentConflict left right hid =
  ∃ λ hL → (hL ∈ StateSummary.heads left)
  × ∃ λ hR → (hR ∈ StateSummary.heads right)
  × (Head.id hL ≡ hid) × (Head.id hR ≡ hid) × (Head.digest hL ≢ Head.digest hR)

reconcileAdmissible : StateSummary → StateSummary → Set
reconcileAdmissible left right =
  (hid : ℕ) → advertises left hid → advertises right hid → digestsAgree left right hid

contentConflict_not_admissible :
  (left right : StateSummary) → (hid : ℕ)
  → contentConflict left right hid
  → ¬ reconcileAdmissible left right
contentConflict_not_admissible _ _ hid (hL , hinL , hR , hinR , hidL , hidR , hneq) hadm =
  hneq (hadm hid (hL , hinL , hidL) (hR , hinR , hidR) hL hinL hR hinR hidL hidR)

fixtureLeft : StateSummary
fixtureLeft = mkStateSummary (mkHead 1 10 ∷ mkHead 2 20 ∷ [])

fixtureRight : StateSummary
fixtureRight = mkStateSummary (mkHead 2 20 ∷ mkHead 3 30 ∷ [])

fixtureConflictL : StateSummary
fixtureConflictL = mkStateSummary (mkHead 1 1 ∷ [])

fixtureConflictR : StateSummary
fixtureConflictR = mkStateSummary (mkHead 1 9 ∷ [])

fixture_union_preserving : unionPreserving fixtureLeft fixtureRight
fixture_union_preserving = unionPreserving_trivial fixtureLeft fixtureRight

fixture_conflict_refused : contentConflict fixtureConflictL fixtureConflictR 1
fixture_conflict_refused =
  mkHead 1 1 , here refl , mkHead 1 9 , here refl , refl , refl , (λ ())

fixture_conflict_blocks_admit : ¬ reconcileAdmissible fixtureConflictL fixtureConflictR
fixture_conflict_blocks_admit =
  contentConflict_not_admissible fixtureConflictL fixtureConflictR 1 fixture_conflict_refused
