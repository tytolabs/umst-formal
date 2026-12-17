-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- UnfoldGibbsKl (UNFOLD-GIBBS-KL-IDENTITY) — twin of
-- Lean/UnfoldGibbsKl.lean and Coq/UnfoldGibbsKl.v. Checked with --safe.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module UnfoldGibbsKl where

open import Data.Empty using (⊥)
open import Data.Product using (_×_; _,_)
open import Data.Rational as ℚ
  using (ℚ; 0ℚ; 1ℚ; _+_; _-_; -_; _*_; _÷_; 1/_; _≤_; _<_; NonZero; positive; nonNegative)
open import Data.Rational.Properties as ℚP
  using (<⇒≤; <-irrefl; <-≤-trans; +-monoˡ-≤; +-inverseʳ;
         *-monoˡ-≤-nonNeg; *-monoʳ-≤-nonNeg; *-zeroˡ; *-zeroʳ; *-inverseˡ; *-inverseʳ;
         *-identityʳ; pos⇒nonZero; *-cancelˡ-<-nonNeg)
open import Data.Rational.Solver using (module +-*-Solver)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)

open +-*-Solver

private
  nzOf : ∀ {x} → 0ℚ < x → NonZero x
  nzOf {x} hx = pos⇒nonZero x ⦃ positive hx ⦄

  inv-nonneg : ∀ {x} → (hx : 0ℚ < x) → 0ℚ ≤ (1/_ x) ⦃ nzOf hx ⦄
  inv-nonneg {x} hx =
    let nz = nzOf hx
        h01 : 0ℚ < 1ℚ
        h01 = ℚ.*<* (Data.Integer.+<+ (Data.Nat.s≤s Data.Nat.z≤n))
        hinv : x * 0ℚ < x * (1/_ x) ⦃ nz ⦄
        hinv = subst (x * 0ℚ <_) (sym (*-inverseʳ x ⦃ nz ⦄)) (subst (_< 1ℚ) (sym (*-zeroʳ x)) h01)
    in <⇒≤ (*-cancelˡ-<-nonNeg x ⦃ nonNegative (<⇒≤ hx) ⦄ hinv)
    where import Data.Integer; import Data.Nat

freeEnergy : ℚ → ℚ → ℚ → ℚ
freeEnergy kBT u h = u - kBT * h

gibbs-kl-identity :
  ∀ kBT f fEq → (hkBT : 0ℚ < kBT) →
  let instance _ = nzOf hkBT in
  kBT * ((f - fEq) ÷ kBT) ≡ f - fEq
gibbs-kl-identity kBT f fEq hkBT =
  let instance nz = nzOf hkBT
      inv = (1/_ kBT) ⦃ nz ⦄
  in trans (solve 3 (λ vk vd vi → vk :* (vd :* vi) := vd :* (vi :* vk)) refl kBT (f - fEq) inv)
           (trans (cong ((f - fEq) *_) (*-inverseˡ kBT ⦃ nz ⦄)) (*-identityʳ (f - fEq)))

gibbs-kl-nonneg-iff :
  ∀ kBT f fEq → (hkBT : 0ℚ < kBT) →
  let instance _ = nzOf hkBT in
  (0ℚ ≤ (f - fEq) ÷ kBT → fEq ≤ f) × (fEq ≤ f → 0ℚ ≤ (f - fEq) ÷ kBT)
gibbs-kl-nonneg-iff kBT f fEq hkBT =
  let instance nz = nzOf hkBT
      hId = gibbs-kl-identity kBT f fEq hkBT
  in ( (λ h →
         let h1 : 0ℚ ≤ f - fEq
             h1 = subst (0ℚ ≤_) hId (subst (λ u → u ≤ kBT * ((f - fEq) ÷ kBT)) (*-zeroʳ kBT) (*-monoˡ-≤-nonNeg kBT ⦃ nonNegative (<⇒≤ hkBT) ⦄ h))
             h2 = +-monoˡ-≤ fEq h1
             hL : 0ℚ + fEq ≡ fEq
             hL = solve 1 (λ x → con 0ℚ :+ x := x) refl fEq
             hR : (f - fEq) + fEq ≡ f
             hR = solve 2 (λ a b → (a :- b) :+ b := a) refl f fEq
         in subst (λ u → u ≤ f) hL (subst (λ v → 0ℚ + fEq ≤ v) hR h2))
     , (λ h →
         let hDiff : 0ℚ ≤ f - fEq
             hDiff = subst (_≤ f - fEq) (+-inverseʳ fEq) (+-monoˡ-≤ (- fEq) h)
             hInv = inv-nonneg hkBT
         in subst (_≤ (f - fEq) ÷ kBT) (*-zeroˡ ((1/_ kBT) ⦃ nz ⦄))
                  (*-monoʳ-≤-nonNeg ((1/_ kBT) ⦃ nz ⦄) ⦃ nonNegative hInv ⦄ hDiff)) )

gibbs-channel-free-energy-descent :
  ∀ kBT fEq fBefore fAfter klBefore klAfter →
  0ℚ < kBT →
  kBT * klBefore ≡ fBefore - fEq →
  kBT * klAfter ≡ fAfter - fEq →
  klAfter ≤ klBefore →
  fAfter ≤ fBefore
gibbs-channel-free-energy-descent kBT fEq fBefore fAfter klBefore klAfter hkBT hB hA hDPI =
  let hMul : fAfter - fEq ≤ fBefore - fEq
      hMul = subst (λ u → u ≤ fBefore - fEq) hA
                   (subst (kBT * klAfter ≤_) hB
                          (*-monoˡ-≤-nonNeg kBT ⦃ nonNegative (<⇒≤ hkBT) ⦄ hDPI))
      hAdd = +-monoˡ-≤ fEq hMul
      hL : (fAfter - fEq) + fEq ≡ fAfter
      hL = solve 2 (λ a b → (a :- b) :+ b := a) refl fAfter fEq
      hR : (fBefore - fEq) + fEq ≡ fBefore
      hR = solve 2 (λ a b → (a :- b) :+ b := a) refl fBefore fEq
  in subst (λ u → u ≤ fBefore) hL (subst (λ v → (fAfter - fEq) + fEq ≤ v) hR hAdd)

non-gibbs-channel-refused :
  ∀ kBT fEq fBefore fAfter klBefore klAfter →
  0ℚ < kBT →
  kBT * klBefore ≡ fBefore - fEq →
  kBT * klAfter ≡ fAfter - fEq →
  fBefore < fAfter →
  ¬ (klAfter ≤ klBefore)
non-gibbs-channel-refused kBT fEq fBefore fAfter klBefore klAfter hkBT hB hA hRaise hDPI =
  <-irrefl refl (<-≤-trans hRaise (gibbs-channel-free-energy-descent kBT fEq fBefore fAfter klBefore klAfter hkBT hB hA hDPI))

equilibrium-zero-kl :
  ∀ kBT fEq → ⦃ nz : NonZero kBT ⦄ → (fEq - fEq) ÷ kBT ≡ 0ℚ
equilibrium-zero-kl kBT fEq ⦃ nz ⦄ =
  trans (cong (_* ((1/_ kBT) ⦃ nz ⦄)) (solve 1 (λ x → x :- x := con 0ℚ) refl fEq))
        (*-zeroˡ ((1/_ kBT) ⦃ nz ⦄))
