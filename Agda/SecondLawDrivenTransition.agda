-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# OPTIONS --safe #-}

module SecondLawDrivenTransition where

open import Data.Rational using (ℚ; _+_; _-_; -_; _≤_; _<_; 0ℚ)
import Data.Rational.Properties as ℚP
open import Data.Rational.Solver using (module +-*-Solver)
open import Data.Product using (_×_; _,_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)

open +-*-Solver

driven-step-admissible :
  ∀ dF wIn kBTI →
  ((dF ≤ wIn + kBTI) → (dF - wIn - kBTI ≤ 0ℚ))
  × ((dF - wIn - kBTI ≤ 0ℚ) → (dF ≤ wIn + kBTI))
driven-step-admissible dF wIn kBTI = fwd , bwd
  where
    fwd : dF ≤ wIn + kBTI → dF - wIn - kBTI ≤ 0ℚ
    fwd h =
      let h1 = ℚP.+-monoˡ-≤ (- (wIn + kBTI)) h
      in subst (λ u → u ≤ 0ℚ)
               (solve 3 (λ a b c → a :+ (:- (b :+ c)) := (a :- b) :- c) refl dF wIn kBTI)
               (subst (λ u → dF + (- (wIn + kBTI)) ≤ u)
                      (solve 2 (λ b c → (b :+ c) :+ (:- (b :+ c)) := con 0ℚ) refl wIn kBTI)
                      h1)
    bwd : dF - wIn - kBTI ≤ 0ℚ → dF ≤ wIn + kBTI
    bwd h =
      let h1 = ℚP.+-monoˡ-≤ (wIn + kBTI) h
      in subst (λ u → u ≤ wIn + kBTI)
               (solve 3 (λ a b c → ((a :- b) :- c) :+ (b :+ c) := a) refl dF wIn kBTI)
               (subst (λ u → (dF - wIn - kBTI) + (wIn + kBTI) ≤ u)
                      (solve 2 (λ b c → con 0ℚ :+ (b :+ c) := b :+ c) refl wIn kBTI)
                      h1)

driven-step-passive-specialization : ∀ dF → dF ≤ 0ℚ + 0ℚ → dF ≤ 0ℚ
driven-step-passive-specialization dF h =
  subst (λ u → dF ≤ u) (ℚP.+-identityˡ 0ℚ) h

driven-step-violation-refused : ∀ dF wIn kBTI → wIn + kBTI < dF → ¬ (dF ≤ wIn + kBTI)
driven-step-violation-refused dF wIn kBTI hViol hLe =
  ℚP.<-irrefl refl (ℚP.<-≤-trans hViol hLe)
