-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# OPTIONS --safe #-}

module LoopHealing where

open import Data.Rational using (ℚ; _+_; _≤_; _<_; 0ℚ)
import Data.Rational.Properties as ℚP
open import Data.Product using (_×_; _,_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (refl; subst)

heal-preserves-admitted-history : ∀ admitted healed → 0ℚ ≤ healed → admitted ≤ admitted + healed
heal-preserves-admitted-history admitted healed hHeal =
  subst (λ u → u ≤ admitted + healed) (ℚP.+-identityʳ admitted) (ℚP.+-monoʳ-≤ admitted hHeal)

heal-compose-monotone :
  ∀ admitted h1 h2 → 0ℚ ≤ h1 → 0ℚ ≤ h2 →
  (admitted ≤ admitted + h1) × (admitted + h1 ≤ admitted + h1 + h2)
heal-compose-monotone admitted h1 h2 hh1 hh2 =
  heal-preserves-admitted-history admitted h1 hh1 ,
  heal-preserves-admitted-history (admitted + h1) h2 hh2

heal-loss-refused : ∀ before after → after < before → ¬ (before ≤ after)
heal-loss-refused before after hLoss hLe =
  ℚP.<-irrefl refl (ℚP.<-≤-trans hLoss hLe)
