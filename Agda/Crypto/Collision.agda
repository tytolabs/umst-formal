-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- UMST — Agda twin of Lean/Crypto/Collision.lean (FORMAL-CRYPTO-NO-VACUOUS-STATEMENT; DRAFT on wip/pq-fable).
-- crypto.collision.exists_of_card_lt over Fin: the pigeonhole principle, proved here from stdlib pieces whose
-- signatures are the same in stdlib 1.x and 2.x (stdlib's own `pigeonhole` changed its conclusion to i < j in 2.x).
module Crypto.Collision where

open import Data.Fin using (Fin; zero; suc; punchOut)
open import Data.Fin.Properties using (_≟_; any?; punchOut-injective; suc-injective)
open import Data.Nat using (ℕ; _<_; s≤s; z≤n)
open import Data.Product using (∃; ∃₂; _×_; _,_)
open import Function using (_∘_)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Crypto.CryptoHypothesis using (Hypothesis)

record Scheme (m k : ℕ) : Set where
  field
    h   : Fin m → Fin k
    hyp : Hypothesis

-- **crypto.collision.from_hypothesis**
SHA3Resistance : ∀ {m k} → Scheme m k → Hypothesis
SHA3Resistance S = Scheme.hyp S

pigeonhole′ : ∀ {k m} → k < m → (f : Fin m → Fin k) → ∃₂ λ i j → i ≢ j × f i ≡ f j
pigeonhole′ (s≤s z≤n) f with f zero
... | ()
pigeonhole′ (s≤s (s≤s k≤m)) f with any? (λ j → f zero ≟ f (suc j))
... | yes (j , f₀≡fⱼ) = zero , suc j , (λ ()) , f₀≡fⱼ
... | no f₀≢fⱼ with pigeonhole′ (s≤s k≤m) (λ j → punchOut (f₀≢fⱼ ∘ (j ,_)))
...   | (i , j , i≢j , fᵢ≡fⱼ) =
  suc i , suc j , i≢j ∘ suc-injective , punchOut-injective (f₀≢fⱼ ∘ (i ,_)) _ fᵢ≡fⱼ

-- **crypto.collision.exists_of_card_lt**
collision-exists-of-card-lt : ∀ {m k} (S : Scheme m k) → k < m →
  ∃₂ λ i j → i ≢ j × Scheme.h S i ≡ Scheme.h S j
collision-exists-of-card-lt S k<m = pigeonhole′ k<m (Scheme.h S)
