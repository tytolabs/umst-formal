-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# OPTIONS --safe #-}

module RefinementsImplySecondLaw where

open import Data.Rational using (ℚ; _+_; _-_; _*_; -_; _≤_; 0ℚ; 1ℚ)
open import Data.Rational.Base using (nonNegative)
import Data.Rational.Properties as ℚP
open import Data.Rational.Solver using (module +-*-Solver)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)

open +-*-Solver

private
  mul-nonneg : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  mul-nonneg {a} {b} ha hb =
    subst (λ u → u ≤ a * b) (ℚP.*-zeroʳ a) (ℚP.*-monoˡ-≤-nonNeg a ⦃ nonNegative ha ⦄ hb)

  add-nonneg : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
  add-nonneg {a} {b} ha hb =
    subst (λ u → u ≤ a + b) (ℚP.+-identityˡ 0ℚ) (ℚP.+-mono-≤ ha hb)

generic-degeneracy-implies-second-law :
  ∀ dE dS temp → dE ≡ 0ℚ → 0ℚ ≤ dS → 0ℚ ≤ temp → dE - temp * dS ≤ 0ℚ
generic-degeneracy-implies-second-law dE dS temp hE hS hT =
  let h1 = mul-nonneg hT hS
      h2 = ℚP.+-monoˡ-≤ (- (temp * dS)) h1
      h3 : - (temp * dS) ≤ 0ℚ
      h3 = subst (λ u → u ≤ 0ℚ)
                 (solve 1 (λ vx → con 0ℚ :+ (:- vx) := :- vx) refl (temp * dS))
                 (subst (λ u → 0ℚ + (- (temp * dS)) ≤ u)
                        (solve 1 (λ vx → vx :+ (:- vx) := con 0ℚ) refl (temp * dS))
                        h2)
      h4 : 0ℚ - temp * dS ≤ 0ℚ
      h4 = subst (λ u → u ≤ 0ℚ)
                 (solve 1 (λ vx → :- vx := con 0ℚ :- vx) refl (temp * dS))
                 h3
  in subst (λ u → u - temp * dS ≤ 0ℚ) (sym hE) h4

f-alpha-one-implies-second-law :
  ∀ u0 u1 s0 s1 temp wIn →
  (u1 - 1ℚ * temp * s1) - (u0 - 1ℚ * temp * s0) ≤ wIn →
  (u1 - temp * s1) - (u0 - temp * s0) ≤ wIn
f-alpha-one-implies-second-law u0 u1 s0 s1 temp wIn hStep =
  subst (λ u → u ≤ wIn)
        (solve 5 (λ vu0 vu1 vs0 vs1 vt →
          (vu1 :- (con 1ℚ :* vt) :* vs1) :- (vu0 :- (con 1ℚ :* vt) :* vs0)
          := (vu1 :- vt :* vs1) :- (vu0 :- vt :* vs0))
          refl u0 u1 s0 s1 temp)
        hStep

housekeeping-excess-implies-second-law :
  ∀ sHk sEx temp wIn dF → 0ℚ ≤ sHk → 0ℚ ≤ sEx → 0ℚ ≤ temp →
  dF ≡ wIn - temp * (sHk + sEx) →
  (0ℚ ≤ sHk + sEx) × (dF ≤ wIn)
housekeeping-excess-implies-second-law sHk sEx temp wIn dF hHk hEx hT hBal =
  let hSum = add-nonneg hHk hEx
      hDiss = mul-nonneg hT hSum
      hSub = ℚP.+-monoˡ-≤ (wIn - temp * (sHk + sEx)) hDiss
      hLe : wIn - temp * (sHk + sEx) ≤ wIn
      hLe = subst (λ u → u ≤ wIn)
                  (solve 2 (λ vw vd → con 0ℚ :+ (vw :- vd) := vw :- vd) refl wIn (temp * (sHk + sEx)))
                  (subst (λ u → 0ℚ + (wIn - temp * (sHk + sEx)) ≤ u)
                         (solve 2 (λ vw vd → vd :+ (vw :- vd) := vw) refl wIn (temp * (sHk + sEx)))
                         hSub)
  in hSum , subst (λ u → u ≤ wIn) (sym hBal) hLe
