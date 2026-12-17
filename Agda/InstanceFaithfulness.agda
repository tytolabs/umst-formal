-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# OPTIONS --safe #-}

-- | InstanceFaithfulness (FORMAL-INSTANCE-FAITHFULNESS-NON-INCREASING-ERROR):
-- Agda (--safe) twin of Lean/InstanceFaithfulness.lean.
module InstanceFaithfulness where

open import Data.Product using (_×_; _,_)
open import Data.Rational using (ℚ; _+_; _-_; _*_; -_; _≤_; 0ℚ; NonNegative; nonNegative)
import Data.Rational.Properties as ℚP
open import Relation.Binary.PropositionalEquality using (subst)

sub-nonneg : ∀ {a b} → a ≤ b → 0ℚ ≤ (b - a)
sub-nonneg {a} {b} h =
  subst (λ v → v ≤ b - a) (ℚP.+-inverseʳ a) (ℚP.+-monoˡ-≤ (- a) h)

mul-nonneg : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
mul-nonneg {a} {b} ha hb =
  subst (λ v → v ≤ a * b) (ℚP.*-zeroʳ a) (ℚP.*-monoˡ-≤-nonNeg a ⦃ nonNegative ha ⦄ hb)

-- 1. instance_faithfulness.conditioning_non_increasing
conditioning-non-increasing : ∀ divBefore ig → 0ℚ ≤ ig → divBefore - ig ≤ divBefore
conditioning-non-increasing divBefore ig hig =
  subst (λ v → divBefore - ig ≤ v) (ℚP.+-identityʳ divBefore)
    (ℚP.+-monoʳ-≤ divBefore (ℚP.neg-antimono-≤ hig))

-- 2. instance_faithfulness.divergence_nonneg
divergence-nonneg : ∀ divBefore ig → ig ≤ divBefore → 0ℚ ≤ divBefore - ig
divergence-nonneg divBefore ig hb = sub-nonneg hb

-- 3. instance_faithfulness.observation_bit_cost_floor
observation-bit-cost-floor : ∀ nBits kTln2 cost → 0ℚ ≤ nBits → 0ℚ ≤ kTln2 → nBits * kTln2 ≤ cost → (0ℚ ≤ nBits * kTln2) × (0ℚ ≤ cost)
observation-bit-cost-floor nBits kTln2 cost hn hkt hc =
  let hp = mul-nonneg hn hkt
  in (hp , ℚP.≤-trans hp hc)

-- 4. instance_faithfulness.sequential_updates_monotone
sequential-updates-monotone : ∀ div0 ig1 ig2 → 0ℚ ≤ ig1 → 0ℚ ≤ ig2 → ((div0 - ig1) - ig2 ≤ div0 - ig1) × (div0 - ig1 ≤ div0)
sequential-updates-monotone div0 ig1 ig2 h1 h2 =
  ( conditioning-non-increasing (div0 - ig1) ig2 h2
  , conditioning-non-increasing div0 ig1 h1
  )
