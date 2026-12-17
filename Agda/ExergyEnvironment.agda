-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# OPTIONS --safe #-}

-- | ExergyEnvironment (FORMAL-EXERGY-RELATIVE-TO-ENVIRONMENT):
-- Agda (--safe) twin of Lean/ExergyEnvironment.lean across laws S1–S7.
module ExergyEnvironment where

open import Data.Product using (_×_; _,_)
open import Data.Rational using (ℚ; _+_; _-_; -_; _≤_; _<_; 0ℚ)
import Data.Rational.Properties as ℚP
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)

exergy : ℚ → ℚ → ℚ
exergy psi psi-eq = psi - psi-eq

net-work : ℚ → ℚ → ℚ
net-work w c = w - c

sub-nonneg : ∀ {a b} → a ≤ b → 0ℚ ≤ (b - a)
sub-nonneg {a} {b} h =
  subst (λ v → v ≤ b - a) (ℚP.+-inverseʳ a) (ℚP.+-monoˡ-≤ (- a) h)

sub-pos : ∀ {a b} → a < b → 0ℚ < (b - a)
sub-pos {a} {b} h =
  subst (λ v → v < b - a) (ℚP.+-inverseʳ a) (ℚP.+-monoˡ-< (- a) h)

-- 1. exergy.nonneg_and_zero_at_eq
nonneg-and-zero-at-eq : ∀ psi psi-eq → psi-eq ≤ psi → (0ℚ ≤ exergy psi psi-eq) × (exergy psi-eq psi-eq ≡ 0ℚ)
nonneg-and-zero-at-eq psi psi-eq hge =
  ( sub-nonneg hge
  , solve 1 (λ x → x :- x := con 0ℚ) refl psi-eq
  )

-- 2. exergy.net_work_bound
net-work-bound : ∀ psi psi-eq w c landauer measure-fb → w ≤ exergy psi psi-eq → 0ℚ ≤ landauer → 0ℚ ≤ measure-fb → landauer + measure-fb ≤ c → net-work w c ≤ exergy psi psi-eq
net-work-bound psi psi-eq w c landauer measure-fb hw hl hm hc =
  let
    hc≥0 : 0ℚ ≤ c
    hc≥0 = ℚP.≤-trans (ℚP.+-mono-≤ hl hm) hc
    hneg : (- c) ≤ 0ℚ
    hneg = ℚP.neg-antimono-≤ hc≥0
    hwc : w - c ≤ w
    hwc = subst (λ v → w - c ≤ v) (ℚP.+-identityʳ w) (ℚP.+-monoʳ-≤ w hneg)
  in ℚP.≤-trans hwc hw

-- 3. exergy.additive_over_tensor
additive-over-tensor : ∀ psi1 psi2 psi-eq1 psi-eq2 → exergy (psi1 + psi2) (psi-eq1 + psi-eq2) ≡ exergy psi1 psi-eq1 + exergy psi2 psi-eq2
additive-over-tensor = solve 4 (λ p1 p2 e1 e2 → (p1 :+ p2) :- (e1 :+ e2) := (p1 :- e1) :+ (p2 :- e2)) refl

-- 4. exergy.store_positive_metastable
store-positive-metastable : ∀ psi psi-eq → psi-eq < psi → 0ℚ < exergy psi psi-eq
store-positive-metastable psi psi-eq hmeta = sub-pos hmeta

-- 5. exergy.composition_preserves_bound
composition-preserves-bound : ∀ w1 c1 e1 w2 c2 e2 → net-work w1 c1 ≤ e1 → net-work w2 c2 ≤ e2 → net-work (w1 + w2) (c1 + c2) ≤ e1 + e2
composition-preserves-bound w1 c1 e1 w2 c2 e2 hb1 hb2 =
  let
    eq : (w1 - c1) + (w2 - c2) ≡ (w1 + w2) - (c1 + c2)
    eq = solve 4 (λ a b c d → (a :- b) :+ (c :- d) := (a :+ c) :- (b :+ d)) refl w1 c1 w2 c2
  in subst (λ v → v ≤ e1 + e2) eq (ℚP.+-mono-≤ hb1 hb2)

-- 6. exergy.environment_relative_shift
environment-relative-shift : ∀ psi psi-eq1 psi-eq2 → exergy psi psi-eq2 ≡ exergy psi psi-eq1 + (psi-eq1 - psi-eq2)
environment-relative-shift = solve 3 (λ p e1 e2 → p :- e2 := (p :- e1) :+ (e1 :- e2)) refl

-- 7. exergy.szilard_bit_bound
szilard-bit-bound : ∀ kTln2 w c → 0ℚ ≤ kTln2 → w ≤ kTln2 → 0ℚ ≤ c → net-work w c ≤ kTln2
szilard-bit-bound kTln2 w c _ hw hc =
  let
    hneg : (- c) ≤ 0ℚ
    hneg = ℚP.neg-antimono-≤ hc
    hwc : w - c ≤ w
    hwc = subst (λ v → w - c ≤ v) (ℚP.+-identityʳ w) (ℚP.+-monoʳ-≤ w hneg)
  in ℚP.≤-trans hwc hw
