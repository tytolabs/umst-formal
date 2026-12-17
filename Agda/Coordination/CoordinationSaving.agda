-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# OPTIONS --safe #-}

module Coordination.CoordinationSaving where

open import Data.Rational using (ℚ; _+_; _-_; _*_; -_; _≤_; 0ℚ)
open import Data.Rational.Base using (nonNegative)
import Data.Rational.Properties as ℚP
open import Data.Rational.Solver using (module +-*-Solver)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (refl; subst)

open +-*-Solver

private
  mul-nonneg : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  mul-nonneg {a} {b} ha hb =
    subst (λ u → u ≤ a * b) (ℚP.*-zeroʳ a) (ℚP.*-monoˡ-≤-nonNeg a ⦃ nonNegative ha ⦄ hb)

glued-erasure-saves-mi :
  ∀ kBT hA hB iAB → 0ℚ ≤ kBT → 0ℚ ≤ iAB →
  kBT * (hA + hB - iAB) ≤ kBT * (hA + hB)
glued-erasure-saves-mi kBT hA hB iAB hK hI =
  let hSub : hA + hB - iAB ≤ hA + hB
      hSub = subst (λ u → u ≤ hA + hB)
                   (solve 3 (λ a b i → con 0ℚ :+ ((a :+ b) :- i) := (a :+ b) :- i) refl hA hB iAB)
                   (subst (λ u → 0ℚ + (hA + hB - iAB) ≤ u)
                          (solve 3 (λ a b i → i :+ ((a :+ b) :- i) := a :+ b) refl hA hB iAB)
                          (ℚP.+-monoˡ-≤ (hA + hB - iAB) hI))
  in ℚP.*-monoˡ-≤-nonNeg kBT ⦃ nonNegative hK ⦄ hSub

mi-bits-allowance-nonneg :
  ∀ kBT ln2 iBits → 0ℚ ≤ kBT → 0ℚ ≤ ln2 → 0ℚ ≤ iBits →
  0ℚ ≤ kBT * ln2 * iBits
mi-bits-allowance-nonneg _ _ _ hK hL hI =
  mul-nonneg (mul-nonneg hK hL) hI

calibration-humility-nonneg : ∀ pHat pEmp → 0ℚ ≤ (pHat - pEmp) * (pHat - pEmp)
calibration-humility-nonneg pHat pEmp with ℚP.≤-total 0ℚ (pHat - pEmp)
... | inj₁ h = mul-nonneg h h
... | inj₂ h =
  let d = pHat - pEmp
      hn : 0ℚ ≤ - d
      hn = subst (λ u → 0ℚ ≤ u) (ℚP.+-identityˡ (- d)) (subst (λ u → u ≤ 0ℚ + (- d)) (ℚP.+-inverseʳ d) (ℚP.+-monoˡ-≤ (- d) h))
      hp = mul-nonneg hn hn
  in subst (λ u → 0ℚ ≤ u) (solve 1 (λ vd → (:- vd) :* (:- vd) := vd :* vd) refl d) hp
