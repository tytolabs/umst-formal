-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# OPTIONS --safe #-}

-- | MaterialTerm (FORMAL-MATERIAL-TERM-ADMISSIBLE-BY-INDUCTION):
-- Agda (--safe) twin of Lean/MaterialTerm.lean.
module MaterialTerm where

open import Data.Rational using (ℚ; _+_; _*_; _≤_; 0ℚ; NonNegative; nonNegative)
import Data.Rational.Properties as ℚP
open import Relation.Binary.PropositionalEquality using (subst)

mul-nonneg : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
mul-nonneg {a} {b} ha hb =
  subst (λ v → v ≤ a * b) (ℚP.*-zeroʳ a) (ℚP.*-monoˡ-≤-nonNeg a ⦃ nonNegative ha ⦄ hb)

-- 1. material_term.phase_admissible
phase-admissible : ∀ d → 0ℚ ≤ d → 0ℚ ≤ d
phase-admissible _ hd = hd

-- 2. material_term.mix_admissible
mix-admissible : ∀ w1 w2 d1 d2 → 0ℚ ≤ w1 → 0ℚ ≤ w2 → 0ℚ ≤ d1 → 0ℚ ≤ d2 → 0ℚ ≤ w1 * d1 + w2 * d2
mix-admissible w1 w2 d1 d2 hw1 hw2 hd1 hd2 =
  ℚP.+-mono-≤ (mul-nonneg hw1 hd1) (mul-nonneg hw2 hd2)

-- 3. material_term.process_admissible
process-admissible : ∀ workFloor d → 0ℚ ≤ workFloor → workFloor ≤ d → 0ℚ ≤ d
process-admissible _ _ hf hm = ℚP.≤-trans hf hm

-- 4. material_term.couple_admissible
couple-admissible : ∀ d1 d2 seamD → 0ℚ ≤ d1 → 0ℚ ≤ d2 → 0ℚ ≤ seamD → 0ℚ ≤ (d1 + d2) + seamD
couple-admissible _ _ _ h1 h2 hs = ℚP.+-mono-≤ (ℚP.+-mono-≤ h1 h2) hs

-- 5. material_term.open_admissible
open-admissible : ∀ dInt wIn massFlux → 0ℚ ≤ dInt → 0ℚ ≤ wIn + massFlux → 0ℚ ≤ dInt + (wIn + massFlux)
open-admissible _ _ _ hd hb = ℚP.+-mono-≤ hd hb

-- 6. material_term.absent_admissible
absent-admissible : 0ℚ ≤ 0ℚ
absent-admissible = ℚP.≤-refl
