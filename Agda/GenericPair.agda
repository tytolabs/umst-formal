-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# OPTIONS --safe #-}

-- | GenericPair (FORMAL-GENERIC-PAIR-CONSERVING-HALF):
-- Agda (--safe) twin of Lean/GenericPair.lean.
module GenericPair where

open import Data.Rational using (ℚ; _+_; _-_; _*_; -_; _≤_; 0ℚ; NonNegative; nonNegative)
import Data.Rational.Properties as ℚP
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)

mul-nonneg : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
mul-nonneg {a} {b} ha hb =
  subst (λ v → v ≤ a * b) (ℚP.*-zeroʳ a) (ℚP.*-monoˡ-≤-nonNeg a ⦃ nonNegative ha ⦄ hb)

sq-nonneg : ∀ u → 0ℚ ≤ u * u
sq-nonneg u with ℚP.≤-total 0ℚ u
... | inj₁ 0≤u = mul-nonneg 0≤u 0≤u
... | inj₂ u≤0 =
  let 0≤-u = ℚP.neg-antimono-≤ u≤0
      eq : (- u) * (- u) ≡ u * u
      eq = solve 1 (λ x → (:- x) :* (:- x) := x :* x) refl u
  in subst (λ v → 0ℚ ≤ v) eq (mul-nonneg 0≤-u 0≤-u)

-- 1. generic_pair.poisson_conserves_energy
poisson-conserves-energy : ∀ l e1 e2 → e1 * (l * e2) + e2 * ((- l) * e1) ≡ 0ℚ
poisson-conserves-energy = solve 3 (λ l e1 e2 → e1 :* (l :* e2) :+ e2 :* ((:- l) :* e1) := con 0ℚ) refl

-- 2. generic_pair.friction_entropy_nondecreasing
friction-entropy-nondecreasing : ∀ m1 m2 s1 s2 → 0ℚ ≤ m1 → 0ℚ ≤ m2 → 0ℚ ≤ m1 * (s1 * s1) + m2 * (s2 * s2)
friction-entropy-nondecreasing m1 m2 s1 s2 hm1 hm2 =
  ℚP.+-mono-≤ (mul-nonneg hm1 (sq-nonneg s1)) (mul-nonneg hm2 (sq-nonneg s2))

-- 3. generic_pair.degeneracy_energy_conserved
degeneracy-energy-conserved : ∀ eDotL eDotM → eDotL ≡ 0ℚ → eDotM ≡ 0ℚ → eDotL + eDotM ≡ 0ℚ
degeneracy-energy-conserved _ _ refl refl = ℚP.+-identityˡ 0ℚ

-- 4. generic_pair.degeneracy_entropy_monotone
degeneracy-entropy-monotone : ∀ sDotL sDotM → sDotL ≡ 0ℚ → 0ℚ ≤ sDotM → 0ℚ ≤ sDotL + sDotM
degeneracy-entropy-monotone _ sDotM refl hm =
  subst (λ v → 0ℚ ≤ v) (sym (ℚP.+-identityˡ sDotM)) hm

-- 5. generic_pair.free_energy_lyapunov
free-energy-lyapunov : ∀ eDot temp sDot → eDot ≡ 0ℚ → 0ℚ ≤ temp → 0ℚ ≤ sDot → eDot - temp * sDot ≤ 0ℚ
free-energy-lyapunov _ temp sDot refl ht hs =
  let hts : 0ℚ ≤ temp * sDot
      hts = mul-nonneg ht hs
      hneg : (- (temp * sDot)) ≤ 0ℚ
      hneg = ℚP.neg-antimono-≤ hts
  in subst (λ v → v ≤ 0ℚ) (sym (ℚP.+-identityˡ (- (temp * sDot)))) hneg
