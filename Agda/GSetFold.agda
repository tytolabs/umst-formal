-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- UMST-Formal: GSetFold.agda
--
-- Twin of Lean/GSetFold.lean and Coq/GSetFold.v: the append-only fold of the Live Board's ledger rows is a
-- grow-only set. A row names its id and the ids it references; the state is a list compared by membership.
--   (1) any permutation of the rows folds to the same state;
--   (2) a property every appended row has, every row of the state has;
--   (3) a target that has arrived stays arrived in every larger state, so a pending reference resolves
--       monotonically, and the pending set of a fold does not depend on the order;
--   (4) the fold is a monoid homomorphism from row lists under append to states under union.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module GSetFold where

open import Data.List using (List; []; _∷_; _++_; foldl)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (∈-resp-↭)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-sym)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Relation.Nullary using (¬_)

-- A ledger row: its id and the ids of the rows it references.
Row : Set
Row = ℕ × List ℕ

-- The state of a ledger: a grow-only set, compared by membership.
State : Set
State = List Row

insertRow : State → Row → State
insertRow s r = r ∷ s

-- The fold of a list of rows: the left fold of insertRow from the empty set.
fold : List Row → State
fold xs = foldl insertRow [] xs

-- Two states hold the same rows.
_≈_ : State → State → Set
s ≈ t = (∀ {r} → r ∈ s → r ∈ t) × (∀ {r} → r ∈ t → r ∈ s)

-- The union of two states.
join : State → State → State
join s t = s ++ t

foldl-mem⁻ : ∀ xs s {r} → r ∈ foldl insertRow s xs → r ∈ s ⊎ r ∈ xs
foldl-mem⁻ []       s p = inj₁ p
foldl-mem⁻ (x ∷ xs) s p with foldl-mem⁻ xs (x ∷ s) p
... | inj₁ (here r≡x) = inj₂ (here r≡x)
... | inj₁ (there q)  = inj₁ q
... | inj₂ q          = inj₂ (there q)

foldl-mem⁺ : ∀ xs s {r} → r ∈ s ⊎ r ∈ xs → r ∈ foldl insertRow s xs
foldl-mem⁺ []       s (inj₁ p)          = p
foldl-mem⁺ (x ∷ xs) s (inj₁ p)          = foldl-mem⁺ xs (x ∷ s) (inj₁ (there p))
foldl-mem⁺ (x ∷ xs) s (inj₂ (here r≡x)) = foldl-mem⁺ xs (x ∷ s) (inj₁ (here r≡x))
foldl-mem⁺ (x ∷ xs) s (inj₂ (there q))  = foldl-mem⁺ xs (x ∷ s) (inj₂ q)

mem-fold⁻ : ∀ xs {r} → r ∈ fold xs → r ∈ xs
mem-fold⁻ xs p with foldl-mem⁻ xs [] p
... | inj₂ q = q

mem-fold⁺ : ∀ xs {r} → r ∈ xs → r ∈ fold xs
mem-fold⁺ xs q = foldl-mem⁺ xs [] (inj₂ q)

-- Law 1: any reordering of the rows folds to the same state.
fold-order-free : ∀ {xs ys} → xs ↭ ys → fold xs ≈ fold ys
fold-order-free p =
  (λ q → mem-fold⁺ _ (∈-resp-↭ p (mem-fold⁻ _ q))) ,
  (λ q → mem-fold⁺ _ (∈-resp-↭ (↭-sym p) (mem-fold⁻ _ q)))

-- Law 2: a property every appended row has, every row of the state has.
fold-preserves-validity : ∀ (P : Row → Set) xs → (∀ {r} → r ∈ xs → P r) → ∀ {r} → r ∈ fold xs → P r
fold-preserves-validity P xs h q = h (mem-fold⁻ xs q)

-- The ids a state holds, and the references of a state whose target row is absent.
ids : State → ℕ → Set
ids s t = ∃ λ r → r ∈ s × proj₁ r ≡ t

pending : State → ℕ → Set
pending s t = (∃ λ r → r ∈ s × t ∈ proj₂ r) × ¬ ids s t

-- Law 3: a reference whose target has arrived is no longer pending in any larger state, and the pending set of a
-- fold does not depend on the order of the rows.
pending-resolves-monotone :
  (∀ s s' t → (∀ {r} → r ∈ s → r ∈ s') → ids s t → ¬ pending s' t) ×
  (∀ {xs ys} → xs ↭ ys → ∀ t → (pending (fold xs) t → pending (fold ys) t) × (pending (fold ys) t → pending (fold xs) t))
pending-resolves-monotone = mono , order
  where
    mono : ∀ s s' t → (∀ {r} → r ∈ s → r ∈ s') → ids s t → ¬ pending s' t
    mono s s' t sub (r , m , eq) (_ , absent) = absent (r , sub m , eq)

    order : ∀ {xs ys} → xs ↭ ys → ∀ t →
      (pending (fold xs) t → pending (fold ys) t) × (pending (fold ys) t → pending (fold xs) t)
    order p t =
      (λ { ((r , m , ref) , absent) →
             (r , proj₁ (fold-order-free p) m , ref) ,
             (λ { (r' , m' , eq) → absent (r' , proj₂ (fold-order-free p) m' , eq) }) }) ,
      (λ { ((r , m , ref) , absent) →
             (r , proj₂ (fold-order-free p) m , ref) ,
             (λ { (r' , m' , eq) → absent (r' , proj₁ (fold-order-free p) m' , eq) }) })

-- Law 4: the fold is a monoid homomorphism from row lists under append to states under union.
fold-append-join : ∀ xs ys → fold (xs ++ ys) ≈ join (fold xs) (fold ys) × fold [] ≡ []
fold-append-join xs ys = (fwd , bwd) , refl
  where
    fwd : ∀ {r} → r ∈ fold (xs ++ ys) → r ∈ join (fold xs) (fold ys)
    fwd q with ∈-++⁻ xs (mem-fold⁻ (xs ++ ys) q)
    ... | inj₁ a = ∈-++⁺ˡ (mem-fold⁺ xs a)
    ... | inj₂ b = ∈-++⁺ʳ (fold xs) (mem-fold⁺ ys b)

    bwd : ∀ {r} → r ∈ join (fold xs) (fold ys) → r ∈ fold (xs ++ ys)
    bwd q with ∈-++⁻ (fold xs) q
    ... | inj₁ a = mem-fold⁺ (xs ++ ys) (∈-++⁺ˡ (mem-fold⁻ xs a))
    ... | inj₂ b = mem-fold⁺ (xs ++ ys) (∈-++⁺ʳ xs (mem-fold⁻ ys b))
