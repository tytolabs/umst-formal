-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- HomogenisationBounds (FORMAL-HOMOGENISATION-HILL-BOUNDS):
-- Exact rational Agda twin of Lean/HomogenisationBounds.lean,
-- Coq/HomogenisationBounds.v, and Haskell/HomogenisationBounds.hs.
-- Checked with --safe.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module HomogenisationBounds where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer as ℤ using (+_; +<+)
open import Data.Nat using (z≤n; s≤s)
open import Data.Product using (_×_; _,_; proj₁)
open import Data.Rational using
  ( ℚ; 0ℚ; 1ℚ; -_; _≤_; _<_; _+_; _*_; _-_; _÷_; 1/_; _<?_; *<*; positive; nonNegative )
open import Data.Rational.Properties using
  ( ≤-total; ≤-trans; <-≤-trans; <⇒≤; <-irrefl; ≮⇒≥
  ; +-mono-≤; +-monoˡ-≤; +-monoʳ-≤; *-monoˡ-≤-nonNeg; *-monoʳ-≤-nonNeg
  ; *-monoˡ-<-pos; *-cancelˡ-<-nonNeg; *-zeroˡ; *-zeroʳ; *-inverseʳ
  ; *-assoc; *-identityʳ; pos⇒nonZero; +-identityˡ; +-identityʳ; +-inverseʳ )
open import Data.Rational.Solver using (module +-*-Solver)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂)
open import Relation.Nullary using (yes; no)

open import Concrete.Gate using (ThermodynamicState)
open import Convex.PassiveRoute using (MassBall; passive-inequality-secondLaw)
open import Process using (SecondLaw; transition; thermodynamic)

open ThermodynamicState using (free-energy)
open +-*-Solver

private
  0<1 : 0ℚ < 1ℚ
  0<1 = *<* (+<+ (s≤s z≤n))

  *-nonneg : ∀ {x y} → 0ℚ ≤ x → 0ℚ ≤ y → 0ℚ ≤ x * y
  *-nonneg {x} {y} hx hy = subst (_≤ x * y) (*-zeroʳ x) (*-monoˡ-≤-nonNeg x ⦃ nonNegative hx ⦄ hy)

  *-pos : ∀ {x y} → 0ℚ < x → 0ℚ < y → 0ℚ < x * y
  *-pos {x} {y} hx hy = subst (_< x * y) (*-zeroˡ y) (*-monoˡ-<-pos y ⦃ positive hy ⦄ hx)

  1/-pos : ∀ {x} → (hx : 0ℚ < x) → 0ℚ < (1/ x) ⦃ pos⇒nonZero x ⦃ positive hx ⦄ ⦄
  1/-pos {x} hx = *-cancelˡ-<-nonNeg x ⦃ nonNegative (<⇒≤ hx) ⦄ hinv
    where
      hinv : x * 0ℚ < x * (1/ x) ⦃ pos⇒nonZero x ⦃ positive hx ⦄ ⦄
      hinv = subst₂ _<_ (sym (*-zeroʳ x))
                        (sym (*-inverseʳ x ⦃ pos⇒nonZero x ⦃ positive hx ⦄ ⦄))
                        0<1

  neg-mul-neg : ∀ d → (- d) * (- d) ≡ d * d
  neg-mul-neg d = solve 1 (λ x → (:- x :* :- x) := (x :* x)) refl d

  sq-nonneg : ∀ d → 0ℚ ≤ d * d
  sq-nonneg d with ≤-total d 0ℚ
  ... | inj₁ d≤0 =
    let 0≤-d : 0ℚ ≤ - d
        0≤-d = subst₂ _≤_ (+-inverseʳ d) (+-identityˡ (- d)) (+-monoˡ-≤ (- d) d≤0)
    in subst (0ℚ ≤_) (neg-mul-neg d) (*-nonneg 0≤-d 0≤-d)
  ... | inj₂ 0≤d = *-nonneg 0≤d 0≤d

  +-pos-l : ∀ {x y} → 0ℚ < x → 0ℚ ≤ y → 0ℚ < x + y
  +-pos-l {x} {y} hx hy =
    <-≤-trans hx (subst (_≤ x + y) (+-identityʳ x) (+-monoʳ-≤ x hy))

  +-pos-r : ∀ {x y} → 0ℚ ≤ x → 0ℚ < y → 0ℚ < x + y
  +-pos-r {x} {y} hx hy =
    <-≤-trans hy (subst (_≤ x + y) (+-identityˡ y) (+-monoˡ-≤ y hx))

voigtMean : ℚ → ℚ → ℚ → ℚ → ℚ
voigtMean f1 f2 e1 e2 = f1 * e1 + f2 * e2

reussDenom : ℚ → ℚ → ℚ → ℚ → ℚ
reussDenom f1 f2 e1 e2 = f1 * e2 + f2 * e1

reussDenom-pos :
  ∀ (f1 f2 e1 e2 : ℚ) →
  0ℚ ≤ f1 → 0ℚ ≤ f2 → f1 + f2 ≡ 1ℚ → 0ℚ < e1 → 0ℚ < e2 →
  0ℚ < reussDenom f1 f2 e1 e2
reussDenom-pos f1 f2 e1 e2 hf1 hf2 hsum he1 he2 with 0ℚ <? f1
... | yes hf1p = +-pos-l (*-pos hf1p he2) (*-nonneg hf2 (<⇒≤ he1))
... | no  hf1z =
  let f1≤0 : f1 ≤ 0ℚ
      f1≤0 = ≮⇒≥ hf1z
      h1≤f2 : 1ℚ ≤ f2
      h1≤f2 = subst₂ _≤_ hsum (+-identityˡ f2) (+-monoˡ-≤ f2 f1≤0)
      hf2p : 0ℚ < f2
      hf2p = <-≤-trans 0<1 h1≤f2
  in +-pos-r (*-nonneg hf1 (<⇒≤ he2)) (*-pos hf2p he1)

reussMean :
  ∀ (f1 f2 e1 e2 : ℚ) → (hden : 0ℚ < reussDenom f1 f2 e1 e2) → ℚ
reussMean f1 f2 e1 e2 hden =
  ((e1 * e2) ÷ reussDenom f1 f2 e1 e2) ⦃ pos⇒nonZero (reussDenom f1 f2 e1 e2) ⦃ positive hden ⦄ ⦄

reussMean-pos :
  ∀ (f1 f2 e1 e2 : ℚ) (hden : 0ℚ < reussDenom f1 f2 e1 e2) →
  0ℚ < e1 → 0ℚ < e2 → 0ℚ < reussMean f1 f2 e1 e2 hden
reussMean-pos f1 f2 e1 e2 hden he1 he2 =
  *-pos (*-pos he1 he2) (1/-pos hden)

-- 1. `homogenisation.reuss_le_voigt`
reuss-le-voigt :
  ∀ (f1 f2 e1 e2 : ℚ) →
  0ℚ ≤ f1 → 0ℚ ≤ f2 → f1 + f2 ≡ 1ℚ → 0ℚ < e1 → 0ℚ < e2 →
  (hden : 0ℚ < reussDenom f1 f2 e1 e2) →
  reussMean f1 f2 e1 e2 hden ≤ voigtMean f1 f2 e1 e2
reuss-le-voigt f1 f2 e1 e2 hf1 hf2 hsum he1 he2 hden =
  let den = reussDenom f1 f2 e1 e2
      invDen = (1/ den) ⦃ pos⇒nonZero den ⦃ positive hden ⦄ ⦄
      f2Eq : f2 ≡ 1ℚ - f1
      f2Eq = trans (sym (solve 2 (λ a b → (a :+ b) :- a := b) refl f1 f2))
                   (subst (λ s → s - f1 ≡ 1ℚ - f1) (sym hsum) refl)
      gapEq : voigtMean f1 f2 e1 e2 * den ≡ e1 * e2 + f1 * f2 * ((e1 - e2) * (e1 - e2))
      gapEq = subst (λ y → voigtMean f1 y e1 e2 * reussDenom f1 y e1 e2 ≡
                           e1 * e2 + f1 * y * ((e1 - e2) * (e1 - e2)))
                    (sym f2Eq)
                    (solve 3 (λ a x y →
                      (a :* x :+ (con 1ℚ :- a) :* y) :* (a :* y :+ (con 1ℚ :- a) :* x)
                      := x :* y :+ a :* (con 1ℚ :- a) :* ((x :- y) :* (x :- y)))
                      refl f1 e1 e2)
      hGapNn : 0ℚ ≤ f1 * f2 * ((e1 - e2) * (e1 - e2))
      hGapNn = *-nonneg (*-nonneg hf1 hf2) (sq-nonneg (e1 - e2))
      hProd : e1 * e2 ≤ voigtMean f1 f2 e1 e2 * den
      hProd = subst (e1 * e2 ≤_) (sym gapEq)
                    (subst (_≤ e1 * e2 + f1 * f2 * ((e1 - e2) * (e1 - e2))) (+-identityʳ (e1 * e2))
                           (+-monoʳ-≤ (e1 * e2) hGapNn))
      hMul : (e1 * e2) * invDen ≤ (voigtMean f1 f2 e1 e2 * den) * invDen
      hMul = *-monoʳ-≤-nonNeg invDen ⦃ nonNegative (<⇒≤ (1/-pos hden)) ⦄ hProd
      hCancel : (voigtMean f1 f2 e1 e2 * den) * invDen ≡ voigtMean f1 f2 e1 e2
      hCancel = trans (*-assoc (voigtMean f1 f2 e1 e2) den invDen)
                      (trans (subst (λ z → voigtMean f1 f2 e1 e2 * z ≡ voigtMean f1 f2 e1 e2 * 1ℚ)
                                    (sym (*-inverseʳ den ⦃ pos⇒nonZero den ⦃ positive hden ⦄ ⦄))
                                    refl)
                             (*-identityʳ (voigtMean f1 f2 e1 e2)))
  in subst ((e1 * e2) * invDen ≤_) hCancel hMul

-- 2. `homogenisation.hill_bounds_bracket`
hill-bounds-bracket :
  ∀ (f1 f2 e1 e2 eEff : ℚ) →
  0ℚ ≤ f1 → 0ℚ ≤ f2 → f1 + f2 ≡ 1ℚ → 0ℚ < e1 → 0ℚ < e2 →
  (hden : 0ℚ < reussDenom f1 f2 e1 e2) →
  reussMean f1 f2 e1 e2 hden ≤ eEff →
  eEff ≤ voigtMean f1 f2 e1 e2 →
  (0ℚ < eEff) ×
  (reussMean f1 f2 e1 e2 hden ≤ eEff) ×
  (eEff ≤ voigtMean f1 f2 e1 e2) ×
  (reussMean f1 f2 e1 e2 hden ≤ voigtMean f1 f2 e1 e2)
hill-bounds-bracket f1 f2 e1 e2 eEff hf1 hf2 hsum he1 he2 hden hlo hhi =
  <-≤-trans (reussMean-pos f1 f2 e1 e2 hden he1 he2) hlo ,
  hlo , hhi ,
  reuss-le-voigt f1 f2 e1 e2 hf1 hf2 hsum he1 he2 hden

-- 3. `homogenisation.hill_effective_passive_secondLaw`
hill-effective-passive-secondLaw :
  ∀ (f1 f2 e1 e2 eEff D : ℚ) {old new : ThermodynamicState} →
  0ℚ ≤ f1 → 0ℚ ≤ f2 → f1 + f2 ≡ 1ℚ → 0ℚ < e1 → 0ℚ < e2 →
  (hden : 0ℚ < reussDenom f1 f2 e1 e2) →
  reussMean f1 f2 e1 e2 hden ≤ eEff →
  eEff ≤ voigtMean f1 f2 e1 e2 →
  0ℚ ≤ D →
  MassBall old new →
  (free-energy new - free-energy old) + D ≤ 0ℚ →
  (0ℚ < eEff) × SecondLaw transition (thermodynamic old new)
hill-effective-passive-secondLaw f1 f2 e1 e2 eEff D hf1 hf2 hsum he1 he2 hden hlo hhi hD hmass hbal =
  proj₁ (hill-bounds-bracket f1 f2 e1 e2 eEff hf1 hf2 hsum he1 he2 hden hlo hhi) ,
  passive-inequality-secondLaw hmass hD hbal
