-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- SupersessionDag (FORMAL-SUPERSESSION-DAG-MONOTONE):
-- Exact Agda twin of Lean/SupersessionDag.lean, Coq/SupersessionDag.v,
-- and Haskell/UMST/SupersessionDag.hs.
-- Checked with --safe.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module SupersessionDag where

open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; _⊔_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-trans; <-trans; <-irrefl; m≤m⊔n; m≤n⊔m; ≤-step)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)
open import Relation.Nullary using (¬_)

-- Non-empty directed path (Edge+) in a supersession graph.
data Reachable {A : Set} (Edge : A → A → Set) : A → A → Set where
  r-single : ∀ {u v} → Edge u v → Reachable Edge u v
  r-step   : ∀ {u v w} → Edge u v → Reachable Edge v w → Reachable Edge u w

reachable-rank-lt :
  ∀ {A : Set} (Edge : A → A → Set) (rank : A → ℕ) →
  (∀ {u v} → Edge u v → rank u < rank v) →
  ∀ {u v} → Reachable Edge u v → rank u < rank v
reachable-rank-lt Edge rank hInc (r-single he)  = hInc he
reachable-rank-lt Edge rank hInc (r-step he hr) = <-trans (hInc he) (reachable-rank-lt Edge rank hInc hr)

-- 1. `supersession_dag.acyclic`
acyclic :
  ∀ {A : Set} (Edge : A → A → Set) (rank : A → ℕ) →
  (∀ {u v} → Edge u v → rank u < rank v) →
  ∀ u → ¬ Reachable Edge u u
acyclic Edge rank hInc u hr = <-irrefl refl (reachable-rank-lt Edge rank hInc hr)

-- Partial UCRS stamp: comparable iff on the same UCRS node.
record PartialStamp : Set where
  constructor mkPartialStamp
  field
    psNode : ℕ
    psSeq  : ℕ

open PartialStamp public

Comparable : PartialStamp → PartialStamp → Set
Comparable s₁ s₂ = psNode s₁ ≡ psNode s₂

StampLe : PartialStamp → PartialStamp → Set
StampLe s₁ s₂ = (psNode s₁ ≡ psNode s₂) × (psSeq s₁ ≤ psSeq s₂)

-- 2. `supersession_dag.monotone_on_comparable`
monotone-on-comparable :
  ∀ {A : Set} (Edge : A → A → Set) (st : A → PartialStamp) →
  (∀ {u v} → Edge u v → Comparable (st u) (st v) → StampLe (st u) (st v)) →
  ∀ {u v w} → Edge u v → Edge v w →
  Comparable (st u) (st v) → Comparable (st v) (st w) →
  StampLe (st u) (st v) × StampLe (st v) (st w) × StampLe (st u) (st w)
monotone-on-comparable Edge st hMono huv hvw hc1 hc2 =
  let h1 = hMono huv hc1
      h2 = hMono hvw hc2
  in h1 , h2 , (trans (proj₁ h1) (proj₁ h2) , ≤-trans (proj₂ h1) (proj₂ h2))

maxId : List ℕ → ℕ
maxId []       = zero
maxId (x ∷ xs) = x ⊔ maxId xs

mem-le-maxId : ∀ {x : ℕ} {xs : List ℕ} → x ∈ xs → x ≤ maxId xs
mem-le-maxId (here refl) = m≤m⊔n _ _
mem-le-maxId (there hx)  = ≤-trans (mem-le-maxId hx) (m≤n⊔m _ _)

compensationNodeId : List ℕ → ℕ
compensationNodeId existing = suc (maxId existing)

-- 3. `supersession_dag.compensation_is_new_node`
compensation-is-new-node :
  ∀ (existing : List ℕ) →
  (¬ (compensationNodeId existing ∈ existing)) ×
  (∀ x → x ∈ existing → x < compensationNodeId existing)
compensation-is-new-node existing =
  (λ hmem → <-irrefl refl (hgt _ hmem)) , hgt
  where
    hgt : ∀ x → x ∈ existing → x < compensationNodeId existing
    hgt x hx = s≤s (mem-le-maxId hx)
