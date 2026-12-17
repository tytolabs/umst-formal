-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# OPTIONS --safe #-}

module FluidDissipation where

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

newtonianPhi : ℚ → ℚ → ℚ
newtonianPhi mu d = mu * d * d

herschelBulkleyPhi : ℚ → ℚ → ℚ → ℚ
herschelBulkleyPhi tauY k gamma = tauY * gamma + k * gamma * gamma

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
        hn = subst (λ u → 0ℚ ≤ u) (ℚP.+-identityˡ (- x)) (subst (λ u → u ≤ 0ℚ + (- x)) (ℚP.+-inverseʳ x) (ℚP.+-monoˡ-≤ (- x) h))
        hp = mul-nonneg hn hn
    in subst (λ u → 0ℚ ≤ u) (solve 1 (λ vx → (:- vx) :* (:- vx) := vx :* vx) refl x) hp

  sq-pos : ∀ x → ¬ (x ≡ 0ℚ) → 0ℚ < x * x
  sq-pos x hne with ℚP.<-cmp 0ℚ x
  ... | tri< h _ _ = mul-pos h h
  ... | tri≈ _ eq _ = ⊥-elim (hne (sym eq))
  ... | tri> _ _ h =
    let hn : 0ℚ < - x
        hn = subst (λ u → 0ℚ < u) (ℚP.+-identityˡ (- x)) (subst (λ u → u < 0ℚ + (- x)) (ℚP.+-inverseʳ x) (ℚP.+-monoˡ-< (- x) h))
        hp = mul-pos hn hn
    in subst (λ u → 0ℚ < u) (solve 1 (λ vx → (:- vx) :* (:- vx) := vx :* vx) refl x) hp

newtonian-phi-nonneg : ∀ mu d → 0ℚ ≤ mu → (0ℚ ≤ newtonianPhi mu d) × (newtonianPhi mu 0ℚ ≡ 0ℚ)
newtonian-phi-nonneg mu d hMu =
  let h1 = mul-nonneg hMu (sq-nonneg d)
      h2 = subst (λ u → 0ℚ ≤ u) (solve 2 (λ vm vd → vm :* (vd :* vd) := (vm :* vd) :* vd) refl mu d) h1
      h0 = solve 1 (λ vm → (vm :* con 0ℚ) :* con 0ℚ := con 0ℚ) refl mu
  in h2 , h0

herschel-bulkley-nonneg :
  ∀ tauY k gamma → 0ℚ ≤ tauY → 0ℚ ≤ k → 0ℚ ≤ gamma →
  (0ℚ ≤ herschelBulkleyPhi tauY k gamma) × (herschelBulkleyPhi tauY k 0ℚ ≡ 0ℚ)
herschel-bulkley-nonneg tauY k gamma hTau hK hG =
  let h1 = mul-nonneg hTau hG
      h2 = mul-nonneg hK hG
      h3 = mul-nonneg h2 hG
      hSum = add-nonneg h1 h3
      h0 = solve 2 (λ vt vk → vt :* con 0ℚ :+ (vk :* con 0ℚ) :* con 0ℚ := con 0ℚ) refl tauY k
  in hSum , h0

negative-viscosity-refused : ∀ mu d → mu < 0ℚ → ¬ (d ≡ 0ℚ) → newtonianPhi mu d < 0ℚ
negative-viscosity-refused mu d hMu hd =
  let hNegMu : 0ℚ < - mu
      hNegMu = subst (λ u → 0ℚ < u) (ℚP.+-identityˡ (- mu)) (subst (λ u → u < 0ℚ + (- mu)) (ℚP.+-inverseʳ mu) (ℚP.+-monoˡ-< (- mu) hMu))
      hPos : 0ℚ < (- mu) * (d * d)
      hPos = mul-pos hNegMu (sq-pos d hd)
      hPos2 : 0ℚ < - (newtonianPhi mu d)
      hPos2 = subst (λ u → 0ℚ < u)
                    (solve 2 (λ vm vd → (:- vm) :* (vd :* vd) := :- ((vm :* vd) :* vd)) refl mu d)
                    hPos
      hLt = ℚP.+-monoˡ-< (newtonianPhi mu d) hPos2
  in subst (λ u → u < 0ℚ)
           (solve 1 (λ vp → con 0ℚ :+ vp := vp) refl (newtonianPhi mu d))
           (subst (λ u → 0ℚ + newtonianPhi mu d < u)
                  (solve 1 (λ vp → (:- vp) :+ vp := con 0ℚ) refl (newtonianPhi mu d))
                  hLt)
