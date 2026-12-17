-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# OPTIONS --safe #-}

module DevelopmentLyapunov where

open import Data.Rational using (ℚ; _+_; _*_; _≤_; _<_; 0ℚ)
open import Data.Rational.Base using (nonNegative)
import Data.Rational.Properties as ℚP
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (refl; subst)

devV : ℚ → ℚ → ℚ → ℚ → ℚ
devV wD d u h = wD * d + u + h

private
  mul-nonneg : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  mul-nonneg {a} {b} ha hb =
    subst (λ u → u ≤ a * b) (ℚP.*-zeroʳ a) (ℚP.*-monoˡ-≤-nonNeg a ⦃ nonNegative ha ⦄ hb)

  add-nonneg : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
  add-nonneg {a} {b} ha hb =
    subst (λ u → u ≤ a + b) (ℚP.+-identityˡ 0ℚ) (ℚP.+-mono-≤ ha hb)

dev-lyapunov-nonneg : ∀ wD d u h → 0ℚ ≤ wD → 0ℚ ≤ d → 0ℚ ≤ u → 0ℚ ≤ h → 0ℚ ≤ devV wD d u h
dev-lyapunov-nonneg _ _ _ _ hw hd hu hh =
  add-nonneg (add-nonneg (mul-nonneg hw hd) hu) hh

dev-lyapunov-step-nonincreasing :
  ∀ wD d0 d1 u0 u1 h0 h1 → 0ℚ ≤ wD → d1 ≤ d0 → u1 ≤ u0 → h1 ≤ h0 →
  devV wD d1 u1 h1 ≤ devV wD d0 u0 h0
dev-lyapunov-step-nonincreasing wD d0 d1 u0 u1 h0 h1 hw hd hu hh =
  let hm = ℚP.*-monoˡ-≤-nonNeg wD ⦃ nonNegative hw ⦄ hd
      h12 = ℚP.+-mono-≤ hm hu
  in ℚP.+-mono-≤ h12 hh

dev-lyapunov-regression-refused : ∀ v0 v1 → v0 < v1 → ¬ (v1 ≤ v0)
dev-lyapunov-regression-refused v0 v1 hLt hLe =
  ℚP.<-irrefl refl (ℚP.<-≤-trans hLt hLe)
