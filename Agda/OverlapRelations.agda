-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- OverlapRelations (FORMAL-OVERLAP-RELATIONS):
-- Exact Agda twin of Lean/OverlapRelations.lean, Coq/OverlapRelations.v,
-- and Haskell/UMST/OverlapRelations.hs.
-- Checked with --safe.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module OverlapRelations where

open import Data.Fin using (Fin; zero; suc)
open import Data.Integer as ℤ using (+_; +<+)
open import Data.Nat using (z≤n; s≤s)
open import Data.Product using (_×_; _,_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; *<*)
open import Data.Rational.Properties using (≤-refl; <-≤-trans; <-irrefl)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)

-- Duplicate relation induced by a canonical key function.
Duplicate : ∀ {A K : Set} → (A → K) → A → A → Set
Duplicate key a b = key a ≡ key b

-- 1. `overlap.duplicate_equivalence`: Duplicate is reflexive, symmetric, and transitive.
duplicate-equivalence :
  ∀ {A K : Set} (key : A → K) →
  (∀ a → Duplicate key a a) ×
  (∀ a b → Duplicate key a b → Duplicate key b a) ×
  (∀ a b c → Duplicate key a b → Duplicate key b c → Duplicate key a c)
duplicate-equivalence key =
  (λ _ → refl) , (λ _ _ h → sym h) , (λ _ _ _ h1 h2 → trans h1 h2)

-- Composes preorder: every capability/requirement of a is met by b.
Composes : ∀ {A B : Set} → (A → B → Set) → A → A → Set
Composes cap a b = ∀ k → cap a k → cap b k

-- 2. `overlap.composes_preorder`: Composes is reflexive and transitive.
composes-preorder :
  ∀ {A B : Set} (cap : A → B → Set) →
  (∀ a → Composes cap a a) ×
  (∀ a b c → Composes cap a b → Composes cap b c → Composes cap a c)
composes-preorder cap =
  (λ _ _ hk → hk) , (λ _ _ _ hab hbc k hk → hbc k (hab k hk))

-- Scored functional-overlap relation at threshold tau.
FunctionalOverlap : ∀ {A : Set} → (A → A → ℚ) → ℚ → A → A → Set
FunctionalOverlap score tau a b = tau ≤ score a b

-- Three-point counterexample on Fin 3: (0,1) and (1,2) score 1, (0,2) scores 0.
cexScore : Fin 3 → Fin 3 → ℚ
cexScore zero            (suc (suc zero)) = 0ℚ
cexScore (suc (suc zero)) zero            = 0ℚ
cexScore _               _                = 1ℚ

cexScore-sym : ∀ x y → cexScore x y ≡ cexScore y x
cexScore-sym zero            zero             = refl
cexScore-sym zero            (suc zero)       = refl
cexScore-sym zero            (suc (suc zero)) = refl
cexScore-sym (suc zero)      zero             = refl
cexScore-sym (suc zero)      (suc zero)       = refl
cexScore-sym (suc zero)      (suc (suc zero)) = refl
cexScore-sym (suc (suc zero)) zero             = refl
cexScore-sym (suc (suc zero)) (suc zero)       = refl
cexScore-sym (suc (suc zero)) (suc (suc zero)) = refl

private
  0<1 : 0ℚ < 1ℚ
  0<1 = *<* (+<+ (s≤s z≤n))

-- 3. `overlap.functional_overlap_symmetric`: FunctionalOverlap is symmetric when score is
-- symmetric, and cexScore witnesses that it is not transitive in general.
functional-overlap-symmetric :
  ∀ {A : Set} (score : A → A → ℚ) →
  (∀ a b → score a b ≡ score b a) →
  (tau : ℚ) →
  (∀ a b → FunctionalOverlap score tau a b → FunctionalOverlap score tau b a) ×
  (∀ x y → cexScore x y ≡ cexScore y x) ×
  FunctionalOverlap cexScore 1ℚ zero (suc zero) ×
  FunctionalOverlap cexScore 1ℚ (suc zero) (suc (suc zero)) ×
  ¬ FunctionalOverlap cexScore 1ℚ zero (suc (suc zero))
functional-overlap-symmetric score hsym tau =
  (λ a b h → subst (tau ≤_) (hsym a b) h) ,
  cexScore-sym ,
  ≤-refl ,
  ≤-refl ,
  (λ h → <-irrefl refl (<-≤-trans 0<1 h))
