-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# OPTIONS --safe #-}

module AdaptiveFoldBlackboxFunctor where

open import Data.Empty using (⊥-elim)
open import Data.Rational using (ℚ; _+_; _*_; -_; _≤_; _<_; 0ℚ)
open import Data.Rational.Base using (nonNegative; positive)
import Data.Rational.Properties as ℚP
open import Data.Rational.Solver using (module +-*-Solver)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)

open +-*-Solver

blackboxPower : ℚ → ℚ → ℚ
blackboxPower g x = g * x * x

private
  mul-nonneg : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  mul-nonneg {a} {b} ha hb =
    subst (λ u → u ≤ a * b) (ℚP.*-zeroʳ a) (ℚP.*-monoˡ-≤-nonNeg a ⦃ nonNegative ha ⦄ hb)

  add-nonneg : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
  add-nonneg {a} {b} ha hb =
    subst (λ u → u ≤ a + b) (ℚP.+-identityˡ 0ℚ) (ℚP.+-mono-≤ ha hb)

  mul-pos : ∀ {a b} → 0ℚ < a → 0ℚ < b → 0ℚ < a * b
  mul-pos {a} {b} ha hb =
    subst (λ u → u < a * b) (ℚP.*-zeroˡ b) (ℚP.*-monoˡ-<-pos b ⦃ positive hb ⦄ ha)

  sq-nonneg : ∀ x → 0ℚ ≤ x * x
  sq-nonneg x with ℚP.≤-total 0ℚ x
  ... | inj₁ h = mul-nonneg h h
  ... | inj₂ h =
    let hn : 0ℚ ≤ - x
        hn = subst (λ u → 0ℚ ≤ u) (ℚP.+-identityˡ (- x))
                   (subst (λ u → u ≤ 0ℚ + (- x)) (ℚP.+-inverseʳ x) (ℚP.+-monoˡ-≤ (- x) h))
        hp = mul-nonneg hn hn
    in subst (λ u → 0ℚ ≤ u) (solve 1 (λ vx → (:- vx) :* (:- vx) := vx :* vx) refl x) hp

  sq-pos : ∀ x → ¬ (x ≡ 0ℚ) → 0ℚ < x * x
  sq-pos x hne with ℚP.<-cmp 0ℚ x
  ... | tri< h _ _ = mul-pos h h
  ... | tri≈ _ eq _ = ⊥-elim (hne (sym eq))
  ... | tri> _ _ h =
    let hn : 0ℚ < - x
        hn = subst (λ u → 0ℚ < u) (ℚP.+-identityˡ (- x))
                   (subst (λ u → u < 0ℚ + (- x)) (ℚP.+-inverseʳ x) (ℚP.+-monoˡ-< (- x) h))
        hp = mul-pos hn hn
    in subst (λ u → 0ℚ < u) (solve 1 (λ vx → (:- vx) :* (:- vx) := vx :* vx) refl x) hp

blackbox-preserves-passivity : ∀ g x → 0ℚ ≤ g → 0ℚ ≤ blackboxPower g x
blackbox-preserves-passivity g x hg =
  let h1 = mul-nonneg hg (sq-nonneg x)
  in subst (λ u → 0ℚ ≤ u) (solve 2 (λ vg vx → vg :* (vx :* vx) := (vg :* vx) :* vx) refl g x) h1

blackbox-parallel-functor-law :
  ∀ g1 g2 x → 0ℚ ≤ g1 → 0ℚ ≤ g2 →
  (blackboxPower (g1 + g2) x ≡ blackboxPower g1 x + blackboxPower g2 x) ×
  (0ℚ ≤ blackboxPower (g1 + g2) x)
blackbox-parallel-functor-law g1 g2 x h1 h2 =
  solve 3 (λ v1 v2 vx → ((v1 :+ v2) :* vx) :* vx := (v1 :* vx) :* vx :+ (v2 :* vx) :* vx) refl g1 g2 x ,
  blackbox-preserves-passivity (g1 + g2) x (add-nonneg h1 h2)

blackbox-series-functor-law :
  ∀ r1 r2 j g x → g < 0ℚ → ¬ (x ≡ 0ℚ) →
  (blackboxPower (r1 + r2) j ≡ blackboxPower r1 j + blackboxPower r2 j) ×
  (blackboxPower g x < 0ℚ)
blackbox-series-functor-law r1 r2 j g x hg hx =
  let hNegG : 0ℚ < - g
      hNegG = subst (λ u → 0ℚ < u) (ℚP.+-identityˡ (- g))
                    (subst (λ u → u < 0ℚ + (- g)) (ℚP.+-inverseʳ g) (ℚP.+-monoˡ-< (- g) hg))
      hPos = mul-pos hNegG (sq-pos x hx)
      hPos2 : 0ℚ < - (blackboxPower g x)
      hPos2 = subst (λ u → 0ℚ < u)
                    (solve 2 (λ vg vx → (:- vg) :* (vx :* vx) := :- ((vg :* vx) :* vx)) refl g x)
                    hPos
      hLt = ℚP.+-monoˡ-< (blackboxPower g x) hPos2
      hNeg : blackboxPower g x < 0ℚ
      hNeg = subst (λ u → u < 0ℚ)
                   (solve 1 (λ vp → con 0ℚ :+ vp := vp) refl (blackboxPower g x))
                   (subst (λ u → 0ℚ + blackboxPower g x < u)
                          (solve 1 (λ vp → (:- vp) :+ vp := con 0ℚ) refl (blackboxPower g x))
                          hLt)
  in solve 3 (λ v1 v2 vj → ((v1 :+ v2) :* vj) :* vj := (v1 :* vj) :* vj :+ (v2 :* vj) :* vj) refl r1 r2 j ,
     hNeg
