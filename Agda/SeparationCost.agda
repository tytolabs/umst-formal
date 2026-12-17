-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# OPTIONS --safe #-}

module SeparationCost where

open import Data.Rational using (ℚ; _*_; _≤_; _<_; 0ℚ)
open import Data.Rational.Base using (nonNegative)
import Data.Rational.Properties as ℚP
open import Data.Product using (_×_; _,_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (refl; subst)

private
  mul-nonneg : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  mul-nonneg {a} {b} ha hb =
    subst (λ u → u ≤ a * b) (ℚP.*-zeroʳ a) (ℚP.*-monoˡ-≤-nonNeg a ⦃ nonNegative ha ⦄ hb)

mixing-entropy-term-nonneg : ∀ x logInvX → 0ℚ ≤ x → 0ℚ ≤ logInvX → 0ℚ ≤ x * logInvX
mixing-entropy-term-nonneg _ _ hx hLog = mul-nonneg hx hLog

separation-work-floor :
  ∀ temp nR dSmix wIn → 0ℚ ≤ temp → 0ℚ ≤ nR → 0ℚ ≤ dSmix →
  temp * (nR * dSmix) ≤ wIn →
  (0ℚ ≤ temp * (nR * dSmix)) × (0ℚ ≤ wIn)
separation-work-floor temp nR dSmix wIn hT hNR hS hFloor =
  let h1 = mul-nonneg hNR hS
      h2 = mul-nonneg hT h1
  in h2 , ℚP.≤-trans h2 hFloor

underfunded-separation-refused : ∀ temp dSmix wIn → wIn < temp * dSmix → ¬ (temp * dSmix ≤ wIn)
underfunded-separation-refused temp dSmix wIn hLt hLe =
  ℚP.<-irrefl refl (ℚP.<-≤-trans hLt hLe)
