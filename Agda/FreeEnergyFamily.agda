-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# OPTIONS --safe #-}

-- | FreeEnergyFamily (FORMAL-FREE-ENERGY-FAMILY-THERMODYNAMIC-LIMIT):
-- Agda (--safe) twin of Lean/FreeEnergyFamily.lean.
module FreeEnergyFamily where

open import Data.Product using (_×_; _,_)
open import Data.Rational using (ℚ; _+_; _-_; _*_; -_; _≤_; 0ℚ; 1ℚ)
import Data.Rational.Properties as ℚP
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)

-- 1. free_energy_family.ordering_min_one_max
ordering-min-one-max : ∀ fMin fOne fMax → fMin ≤ fOne → fOne ≤ fMax → (fMin ≤ fOne) × (fOne ≤ fMax) × (fMin ≤ fMax)
ordering-min-one-max fMin fOne fMax h1 h2 = (h1 , h2 , ℚP.≤-trans h1 h2)

-- 2. free_energy_family.monotone_under_thermal_op
monotone-under-thermal-op : ∀ fAlpha d → 0ℚ ≤ d → fAlpha - d ≤ fAlpha
monotone-under-thermal-op fAlpha d hd =
  let hneg = ℚP.neg-antimono-≤ hd
  in subst (λ v → fAlpha - d ≤ v) (ℚP.+-identityʳ fAlpha) (ℚP.+-monoʳ-≤ fAlpha hneg)

-- 3. free_energy_family.additive_on_products
additive-on-products : ∀ fp fq eqp eqq → (fp + fq) - (eqp + eqq) ≡ (fp - eqp) + (fq - eqq)
additive-on-products = solve 4 (λ a b c d → (a :+ b) :- (c :+ d) := (a :- c) :+ (b :- d)) refl

-- 4. free_energy_family.extractable_work_bound
extractable-work-bound : ∀ wExt fMin fOne fEq → wExt ≤ fMin - fEq → fMin ≤ fOne → (wExt ≤ fMin - fEq) × (wExt ≤ fOne - fEq)
extractable-work-bound wExt fMin fOne fEq hw hord =
  ( hw
  , ℚP.≤-trans hw (ℚP.+-monoˡ-≤ (- fEq) hord)
  )

-- 5. free_energy_family.formation_work_bound
formation-work-bound : ∀ wExt wForm fMin fOne fMax fEq → fMin ≤ fOne → fOne ≤ fMax → wExt ≤ fMin - fEq → fMax - fEq ≤ wForm → (fOne - fEq ≤ wForm) × (wExt ≤ wForm)
formation-work-bound wExt wForm fMin fOne fMax fEq h1 h2 hext hform =
  let
    h1form : fOne - fEq ≤ wForm
    h1form = ℚP.≤-trans (ℚP.+-monoˡ-≤ (- fEq) h2) hform
    hminform : fMin - fEq ≤ wForm
    hminform = ℚP.≤-trans (ℚP.+-monoˡ-≤ (- fEq) h1) h1form
  in (h1form , ℚP.≤-trans hext hminform)

-- 6. free_energy_family.iid_collapse_per_copy (using invN with n * invN ≡ 1ℚ)
iid-collapse-per-copy : ∀ n invN fOne → n * invN ≡ 1ℚ → (n * fOne) * invN ≡ fOne
iid-collapse-per-copy n invN fOne hinv =
  let
    rearr : (n * fOne) * invN ≡ (n * invN) * fOne
    rearr = solve 3 (λ a b c → (a :* c) :* b := (a :* b) :* c) refl n invN fOne
    step1 : (n * fOne) * invN ≡ 1ℚ * fOne
    step1 = subst (λ v → (n * fOne) * invN ≡ v * fOne) hinv rearr
  in subst (λ v → (n * fOne) * invN ≡ v) (ℚP.*-identityˡ fOne) step1
