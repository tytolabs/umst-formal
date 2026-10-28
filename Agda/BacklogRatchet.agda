-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- UMST-Formal: BacklogRatchet.agda
--
-- Twin of Lean/BacklogRatchet.lean and Coq/BacklogRatchet.v: the backlog ratchet of worklist apply in the
-- passive-route form. The open-cell count is the potential; a step files f cells, removes r open cells and follows
-- c closes, conserves cells (o' + r + c = o + f) and is admitted when f <= r + c. (1) An admitted step never raises
-- the open count. (2) Over a chain of admitted steps the drop of the open count equals the summed dissipation, so
-- the final count is at most the starting one. (3) Two admitted steps compose to one admitted step whose counts are
-- the sums. Zero postulate.
------------------------------------------------------------------------

module BacklogRatchet where

open import Data.Nat using (ℕ; _+_; _∸_; _≤_)
open import Data.Nat.Properties
  using (+-assoc; +-comm; +-cancelʳ-≡; +-cancelʳ-≤; +-mono-≤; +-monoʳ-≤; ≤-trans; ≤-reflexive; m+[n∸m]≡n; m≤m+n;
         +-commutativeSemigroup)
open import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup using (interchange)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; module ≡-Reasoning)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:=_)

-- The ratchet's admission predicate: the filed cells are covered by the removals and the closes.
Admits : ℕ → ℕ → ℕ → Set
Admits f r c = f ≤ r + c

-- One step conserves cells.
Conserves : ℕ → ℕ → ℕ → ℕ → ℕ → Set
Conserves o o' f r c = o' + r + c ≡ o + f

step-nonincreasing : ∀ {o o' f r c} → Admits f r c → Conserves o o' f r c → o' ≤ o
step-nonincreasing {o} {o'} {f} {r} {c} ha hc =
  +-cancelʳ-≤ (r + c) o' o
    (≤-trans (≤-reflexive (trans (sym (+-assoc o' r c)) hc)) (+-monoʳ-≤ o ha))

-- A chain of admitted, conserving steps from open count o to open count o', carrying its summed dissipation.
data Chain : ℕ → ℕ → ℕ → Set where
  refl-chain : ∀ o → Chain o o 0
  step-chain : ∀ {o o₁ o₂ d} f r c → Admits f r c → Conserves o o₁ f r c → Chain o₁ o₂ d →
               Chain o o₂ (d + (r + c ∸ f))

chain-dissipation : ∀ {o o' d} → Chain o o' d → o' + d ≡ o
chain-dissipation (refl-chain o) = +-comm o 0
chain-dissipation {o} {o₂} (step-chain {o₁ = o₁} {d = d} f r c ha hc ch) =
  begin
    o₂ + (d + k)  ≡⟨ sym (+-assoc o₂ d k) ⟩
    o₂ + d + k    ≡⟨ cong (_+ k) (chain-dissipation ch) ⟩
    o₁ + k        ≡⟨ +-cancelʳ-≡ f (o₁ + k) o shifted ⟩
    o             ∎
  where
    open ≡-Reasoning
    k = r + c ∸ f
    shifted : o₁ + k + f ≡ o + f
    shifted = begin
      o₁ + k + f     ≡⟨ +-assoc o₁ k f ⟩
      o₁ + (k + f)   ≡⟨ cong (o₁ +_) (+-comm k f) ⟩
      o₁ + (f + k)   ≡⟨ cong (o₁ +_) (m+[n∸m]≡n ha) ⟩
      o₁ + (r + c)   ≡⟨ sym (+-assoc o₁ r c) ⟩
      o₁ + r + c     ≡⟨ hc ⟩
      o + f          ∎

chain-nonincreasing : ∀ {o o' d} → Chain o o' d → o' ≤ o
chain-nonincreasing {o} {o'} {d} ch =
  ≤-trans (m≤m+n o' d) (≤-reflexive (chain-dissipation ch))

admits-compose : ∀ {f₁ r₁ c₁ f₂ r₂ c₂} → Admits f₁ r₁ c₁ → Admits f₂ r₂ c₂ →
                 Admits (f₁ + f₂) (r₁ + r₂) (c₁ + c₂)
admits-compose {f₁} {r₁} {c₁} {f₂} {r₂} {c₂} h₁ h₂ =
  ≤-trans (+-mono-≤ h₁ h₂) (≤-reflexive (interchange r₁ c₁ r₂ c₂))

conservation-compose : ∀ {o₀ o₁ o₂ f₁ r₁ c₁ f₂ r₂ c₂} →
  Conserves o₀ o₁ f₁ r₁ c₁ → Conserves o₁ o₂ f₂ r₂ c₂ →
  Conserves o₀ o₂ (f₁ + f₂) (r₁ + r₂) (c₁ + c₂)
conservation-compose {o₀} {o₁} {o₂} {f₁} {r₁} {c₁} {f₂} {r₂} {c₂} h₁ h₂ =
  begin
    o₂ + (r₁ + r₂) + (c₁ + c₂)  ≡⟨ solve 5 (λ o r₁ r₂ c₁ c₂ → o :+ (r₁ :+ r₂) :+ (c₁ :+ c₂) := (o :+ r₂ :+ c₂) :+ (r₁ :+ c₁))
                                          refl o₂ r₁ r₂ c₁ c₂ ⟩
    (o₂ + r₂ + c₂) + (r₁ + c₁)  ≡⟨ cong (_+ (r₁ + c₁)) h₂ ⟩
    (o₁ + f₂) + (r₁ + c₁)       ≡⟨ solve 4 (λ o f₂ r₁ c₁ → (o :+ f₂) :+ (r₁ :+ c₁) := (o :+ r₁ :+ c₁) :+ f₂)
                                          refl o₁ f₂ r₁ c₁ ⟩
    (o₁ + r₁ + c₁) + f₂         ≡⟨ cong (_+ f₂) h₁ ⟩
    (o₀ + f₁) + f₂              ≡⟨ +-assoc o₀ f₁ f₂ ⟩
    o₀ + (f₁ + f₂)              ∎
  where open ≡-Reasoning
