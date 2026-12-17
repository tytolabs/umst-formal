-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- BarrierSubcycle (FORMAL-BARRIER-SUBCYCLE) — twin of
-- Lean/BarrierSubcycle.lean and Coq/BarrierSubcycle.v.
-- Checked with --safe.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module BarrierSubcycle where

open import Data.Empty using (⊥)
open import Data.Integer as ℤ using (+_; +<+)
open import Data.Nat using (ℕ; zero; suc; z≤n; s≤s)
open import Data.Product using (_×_; _,_)
open import Data.Rational as ℚ
  using (ℚ; 0ℚ; 1ℚ; _+_; _-_; -_; _*_; _÷_; 1/_; _≤_; _<_; _⊓_; NonZero; *<*; positive; nonNegative)
open import Data.Rational.Properties as ℚP
  using (≤-refl; ≤-trans; ≤-total; <⇒≤; <-irrefl; ≤-<-trans;
         +-mono-≤; +-monoˡ-≤; +-monoʳ-≤; +-identityʳ; +-inverseʳ;
         *-monoˡ-≤-nonNeg; *-monoʳ-≤-nonNeg; *-zeroˡ; *-zeroʳ; *-inverseˡ; *-inverseʳ;
         *-identityʳ; *-cancelˡ-<-nonNeg; pos⇒nonZero; ⊓-glb; p⊓q≤p; p⊓q≤q)
open import Data.Rational.Solver using (module +-*-Solver)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)

open +-*-Solver

private
  0<1 : 0ℚ < 1ℚ
  0<1 = *<* (+<+ (s≤s z≤n))

  two : ℚ
  two = 1ℚ + 1ℚ

  0<two : 0ℚ < two
  0<two = ℚP.+-mono-< 0<1 0<1

  nzOf : ∀ {x} → 0ℚ < x → NonZero x
  nzOf {x} hx = pos⇒nonZero x ⦃ positive hx ⦄

  mul-nonneg : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  mul-nonneg {a} {b} ha hb =
    subst (_≤ a * b) (*-zeroʳ a) (*-monoˡ-≤-nonNeg a ⦃ nonNegative ha ⦄ hb)

  sub-nonneg : ∀ {p q} → p ≤ q → 0ℚ ≤ q - p
  sub-nonneg {p} {q} hpq = subst (_≤ q - p) (+-inverseʳ p) (+-monoˡ-≤ (- p) hpq)

  sq-nonneg : ∀ x → 0ℚ ≤ x * x
  sq-nonneg x with ≤-total x 0ℚ
  ... | inj₁ hx0 =
        let hnx : 0ℚ ≤ - x
            hnx = subst (0ℚ ≤_) (solve 1 (λ v → con 0ℚ :- v := :- v) refl x) (sub-nonneg hx0)
        in subst (0ℚ ≤_) (solve 1 (λ v → (:- v) :* (:- v) := v :* v) refl x) (mul-nonneg hnx hnx)
  ... | inj₂ h0x = mul-nonneg h0x h0x

  inv-nonneg : ∀ {x} → (hx : 0ℚ < x) → 0ℚ ≤ (1/_ x) ⦃ nzOf hx ⦄
  inv-nonneg {x} hx =
    let nz = nzOf hx
        hinv : x * 0ℚ < x * (1/_ x) ⦃ nz ⦄
        hinv = subst (x * 0ℚ <_) (sym (*-inverseʳ x ⦃ nz ⦄)) (subst (_< 1ℚ) (sym (*-zeroʳ x)) 0<1)
    in <⇒≤ (*-cancelˡ-<-nonNeg x ⦃ nonNegative (<⇒≤ hx) ⦄ hinv)

natToQ : ℕ → ℚ
natToQ zero = 0ℚ
natToQ (suc k) = natToQ k + 1ℚ

private
  natToQ-nonneg : ∀ n → 0ℚ ≤ natToQ n
  natToQ-nonneg zero = ≤-refl
  natToQ-nonneg (suc k) =
    subst (λ u → u ≤ natToQ k + 1ℚ) (+-identityʳ 0ℚ) (+-mono-≤ (natToQ-nonneg k) (<⇒≤ 0<1))

  natToQ-pos : ∀ k → 0ℚ < natToQ (suc k)
  natToQ-pos k =
    subst (λ u → u < natToQ k + 1ℚ) (+-identityʳ 0ℚ) (ℚP.+-mono-≤-< (natToQ-nonneg k) 0<1)

qPow : ℚ → ℕ → ℚ
qPow _ zero = 1ℚ
qPow x (suc k) = x * qPow x k

bernoulli-ineq-q : ∀ x → (- 1ℚ) ≤ x → ∀ n → 1ℚ + natToQ n * x ≤ qPow (1ℚ + x) n
bernoulli-ineq-q x hx zero =
  subst (λ u → u ≤ 1ℚ) (solve 1 (λ vx → con 1ℚ := con 1ℚ :+ con 0ℚ :* vx) refl x) ≤-refl
bernoulli-ineq-q x hx (suc k) =
  let ih = bernoulli-ineq-q x hx k
      h1x : 0ℚ ≤ 1ℚ + x
      h1x = subst (0ℚ ≤_) (solve 1 (λ vx → vx :- (:- con 1ℚ) := con 1ℚ :+ vx) refl x) (sub-nonneg hx)
      hMul : (1ℚ + x) * (1ℚ + natToQ k * x) ≤ (1ℚ + x) * qPow (1ℚ + x) k
      hMul = *-monoˡ-≤-nonNeg (1ℚ + x) ⦃ nonNegative h1x ⦄ ih
      hSq : 0ℚ ≤ natToQ k * (x * x)
      hSq = mul-nonneg (natToQ-nonneg k) (sq-nonneg x)
      hAdd : 1ℚ + (natToQ k + 1ℚ) * x ≤ (1ℚ + (natToQ k + 1ℚ) * x) + natToQ k * (x * x)
      hAdd = subst (λ u → u ≤ (1ℚ + (natToQ k + 1ℚ) * x) + natToQ k * (x * x))
                   (+-identityʳ (1ℚ + (natToQ k + 1ℚ) * x))
                   (+-monoʳ-≤ (1ℚ + (natToQ k + 1ℚ) * x) hSq)
      hAlg : (1ℚ + (natToQ k + 1ℚ) * x) + natToQ k * (x * x) ≡ (1ℚ + x) * (1ℚ + natToQ k * x)
      hAlg = solve 2 (λ vk vx → (con 1ℚ :+ (vk :+ con 1ℚ) :* vx) :+ vk :* (vx :* vx)
                              := (con 1ℚ :+ vx) :* (con 1ℚ :+ vk :* vx)) refl (natToQ k) x
  in ≤-trans (subst (1ℚ + (natToQ k + 1ℚ) * x ≤_) hAlg hAdd) hMul

bernoulli-subcycle-floor :
  ∀ g k → g ≤ natToQ (suc k) →
  let instance _ = nzOf (natToQ-pos k) in
  1ℚ - g ≤ qPow (1ℚ - g ÷ natToQ (suc k)) (suc k)
bernoulli-subcycle-floor g k hLe =
  let nq = natToQ (suc k)
      hnpos = natToQ-pos k
      instance nz = nzOf hnpos
      inv = (1/_ nq) ⦃ nz ⦄
      hDiv : g ÷ nq ≤ 1ℚ
      hDiv = subst (g ÷ nq ≤_) (*-inverseʳ nq ⦃ nz ⦄)
                   (subst (λ u → u ≤ nq * inv) (solve 2 (λ vg vi → vg :* vi := vg :* vi) refl g inv)
                          (*-monoʳ-≤-nonNeg inv ⦃ nonNegative (inv-nonneg hnpos) ⦄ hLe))
      hx : (- 1ℚ) ≤ - (g ÷ nq)
      hx = subst (λ u → u ≤ - (g ÷ nq))
                 (solve 1 (λ v1 → con 0ℚ :+ (:- v1) := :- v1) refl 1ℚ)
                 (subst (λ u → 0ℚ + (- 1ℚ) ≤ u)
                        (solve 2 (λ vd v1 → (v1 :- vd) :+ (:- v1) := :- vd) refl (g ÷ nq) 1ℚ)
                        (+-monoˡ-≤ (- 1ℚ) (sub-nonneg hDiv)))
      hB = bernoulli-ineq-q (- (g ÷ nq)) hx (suc k)
      hL : 1ℚ + nq * (- (g ÷ nq)) ≡ 1ℚ - g
      hL = trans (solve 3 (λ vn vg vi → con 1ℚ :+ vn :* (:- (vg :* vi)) := con 1ℚ :- vg :* (vi :* vn)) refl nq g inv)
                 (trans (cong (λ u → 1ℚ - g * u) (*-inverseˡ nq ⦃ nz ⦄))
                        (cong (λ z → 1ℚ - z) (*-identityʳ g)))
      hR : 1ℚ + (- (g ÷ nq)) ≡ 1ℚ - g ÷ nq
      hR = refl
  in subst (λ u → u ≤ qPow (1ℚ - g ÷ nq) (suc k)) hL hB

bernoulli-half-step-refusal :
  ∀ g →
  let instance _ = nzOf 0<two in
  ¬ ((1ℚ - g ÷ two) * (1ℚ - g ÷ two) < 1ℚ - g)
bernoulli-half-step-refusal g hLt =
  let instance nz = nzOf 0<two
      half = (1/_ two) ⦃ nz ⦄
      h2 : two * half ≡ 1ℚ
      h2 = *-inverseʳ two ⦃ nz ⦄
      hSq = sq-nonneg (g ÷ two)
      hId : (1ℚ - g ÷ two) * (1ℚ - g ÷ two) ≡ (1ℚ - g) + (g ÷ two) * (g ÷ two)
      hId = trans (solve 2 (λ vg vh → (con 1ℚ :- vg :* vh) :* (con 1ℚ :- vg :* vh)
                                    := (con 1ℚ :- vg :* (con two :* vh)) :+ (vg :* vh) :* (vg :* vh)) refl g half)
                  (trans (cong (λ u → (1ℚ - g * u) + (g ÷ two) * (g ÷ two)) h2)
                         (cong (λ u → (1ℚ - u) + (g ÷ two) * (g ÷ two)) (*-identityʳ g)))
      hGe : 1ℚ - g ≤ (1ℚ - g ÷ two) * (1ℚ - g ÷ two)
      hGe = subst (1ℚ - g ≤_) (sym hId)
                  (subst (λ u → u ≤ (1ℚ - g) + (g ÷ two) * (g ÷ two)) (+-identityʳ (1ℚ - g))
                         (+-monoʳ-≤ (1ℚ - g) hSq))
  in <-irrefl refl (≤-<-trans hGe hLt)

min-barrier-nonneg-iff :
  ∀ b1 b2 → (0ℚ ≤ (b1 ⊓ b2) → (0ℚ ≤ b1) × (0ℚ ≤ b2)) × (((0ℚ ≤ b1) × (0ℚ ≤ b2)) → 0ℚ ≤ (b1 ⊓ b2))
min-barrier-nonneg-iff b1 b2 =
  ( (λ h → (≤-trans h (p⊓q≤p b1 b2) , ≤-trans h (p⊓q≤q b1 b2)))
  , (λ (h1 , h2) → ⊓-glb h1 h2) )
