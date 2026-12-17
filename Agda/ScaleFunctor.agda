-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# OPTIONS --safe #-}

-- | ScaleFunctor (FORMAL-SCALE-FUNCTOR-PRESERVES-ADMISSIBILITY):
-- Agda (--safe) twin of Lean/ScaleFunctor.lean.
module ScaleFunctor where

open import Data.Rational using (ℚ; _+_; _-_; -_; _≤_; 0ℚ)
import Data.Rational.Properties as ℚP
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)

-- 1. scale_functor.preserves_admissibility
preserves-admissibility : ∀ dFine dCoarseOverhead → 0ℚ ≤ dFine → 0ℚ ≤ dCoarseOverhead → 0ℚ ≤ dFine + dCoarseOverhead
preserves-admissibility _ _ hf hc = ℚP.+-mono-≤ hf hc

-- 2. scale_functor.energy_balance_up_to_dissipation
energy-balance-up-to-dissipation : ∀ eFine diss → 0ℚ ≤ diss → eFine - diss ≤ eFine
energy-balance-up-to-dissipation eFine diss hd =
  subst (λ v → eFine - diss ≤ v) (ℚP.+-identityʳ eFine)
    (ℚP.+-monoʳ-≤ eFine (ℚP.neg-antimono-≤ hd))

-- 3. scale_functor.monoidal_additive
monoidal-additive : ∀ d1 o1 d2 o2 → (d1 + o1) + (d2 + o2) ≡ (d1 + d2) + (o1 + o2)
monoidal-additive = solve 4 (λ a b c d → (a :+ b) :+ (c :+ d) := (a :+ c) :+ (b :+ d)) refl

-- 4. scale_functor.hill_bounds_sandwich
hill-bounds-sandwich : ∀ eReuss eEff eVoigt → eReuss ≤ eEff → eEff ≤ eVoigt → eReuss ≤ eVoigt
hill-bounds-sandwich _ _ _ hr hv = ℚP.≤-trans hr hv

-- 5. scale_functor.refinement_section_id
refinement-section-id : ∀ {C F : Set} (coarsen : F → C) (refine : C → F) → (∀ x → coarsen (refine x) ≡ x) → ∀ x → coarsen (refine x) ≡ x
refinement-section-id _ _ hsec x = hsec x
