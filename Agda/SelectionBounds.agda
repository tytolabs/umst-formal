-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- SelectionBounds (SEL-L3-BOUNDS-LEAN) — twin of
-- Lean/SelectionBounds.lean and Coq/SelectionBounds.v. Checked with
-- --safe: composes HomogenisationBounds for Voigt-Reuss, Hashin-Shtrikman
-- and Mori-Tanaka effective bulk modulus bounds, plus exact division-free
-- Ashby performance-index ordering.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module SelectionBounds where

open import Data.Integer as ℤ using (+_; +<+)
open import Data.Nat using (ℕ; zero; suc; z≤n; s≤s)
open import Data.Product using (_×_; _,_; proj₂)
open import Data.Rational as ℚ
  using (ℚ; 0ℚ; 1ℚ; _+_; _-_; -_; _*_; _÷_; 1/_; _≤_; _<_; NonZero; *<*; positive; nonNegative)
open import Data.Rational.Properties as ℚP
  using (≤-refl; ≤-trans; <-≤-trans; ≤-<-trans; ≤-total; ≤-antisym; <⇒≤;
         +-mono-≤; +-mono-<; +-monoˡ-≤; +-monoʳ-≤; +-monoʳ-<; +-identityʳ; +-inverseʳ;
         *-monoˡ-≤-nonNeg; *-monoʳ-≤-nonNeg; *-monoˡ-<-pos; *-zeroˡ; *-zeroʳ;
         *-inverseˡ; *-inverseʳ; *-cancelˡ-<-nonNeg; *-identityʳ; pos⇒nonZero)
open import Data.Rational.Solver using (module +-*-Solver)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import HomogenisationBounds
  using (voigtMean; reussDenom; reussDenom-pos; reussMean; reuss-le-voigt)

open +-*-Solver

private
  nzOf : ∀ {x} → 0ℚ < x → NonZero x
  nzOf {x} hx = pos⇒nonZero x ⦃ positive hx ⦄

  0<1 : 0ℚ < 1ℚ
  0<1 = *<* (+<+ (s≤s z≤n))

  three : ℚ
  three = 1ℚ + 1ℚ + 1ℚ

  four : ℚ
  four = three + 1ℚ

  0<three : 0ℚ < three
  0<three = +-mono-< (+-mono-< 0<1 0<1) 0<1

  0<four : 0ℚ < four
  0<four = +-mono-< 0<three 0<1

  mul-nonneg : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  mul-nonneg {a} {b} ha hb =
    subst (_≤ a * b) (*-zeroʳ a) (*-monoˡ-≤-nonNeg a ⦃ nonNegative ha ⦄ hb)

  mul-pos : ∀ {a b} → 0ℚ < a → 0ℚ < b → 0ℚ < a * b
  mul-pos {a} {b} ha hb =
    subst (_< a * b) (*-zeroˡ b) (*-monoˡ-<-pos b ⦃ positive hb ⦄ ha)

  sub-nonneg : ∀ {p q} → p ≤ q → 0ℚ ≤ q - p
  sub-nonneg {p} {q} hpq = subst (_≤ q - p) (+-inverseʳ p) (+-monoˡ-≤ (- p) hpq)

  sq-nonneg : ∀ x → 0ℚ ≤ x * x
  sq-nonneg x with ≤-total x 0ℚ
  ... | inj₁ hx0 =
        let hnx : 0ℚ ≤ - x
            hnx = subst (0ℚ ≤_) (solve 1 (λ v → con 0ℚ :- v := :- v) refl x) (sub-nonneg hx0)
        in subst (0ℚ ≤_) (solve 1 (λ v → (:- v) :* (:- v) := v :* v) refl x) (mul-nonneg hnx hnx)
  ... | inj₂ h0x = mul-nonneg h0x h0x

  inv-pos : ∀ {x} → (hx : 0ℚ < x) → 0ℚ < (1/_ x) ⦃ nzOf hx ⦄
  inv-pos {x} hx =
    let nz = nzOf hx
        hinv : x * 0ℚ < x * (1/_ x) ⦃ nz ⦄
        hinv = subst (x * 0ℚ <_) (sym (ℚP.*-inverseʳ x ⦃ nz ⦄))
                     (subst (_< 1ℚ) (sym (*-zeroʳ x)) 0<1)
    in ℚP.*-cancelˡ-<-nonNeg x ⦃ nonNegative (<⇒≤ hx) ⦄ hinv

  div-le-iff : ∀ a b c d → (hb : 0ℚ < b) → (hd : 0ℚ < d) →
               let instance _ = nzOf hb
                   instance _ = nzOf hd
               in (a ÷ b ≤ c ÷ d → a * d ≤ c * b) × (a * d ≤ c * b → a ÷ b ≤ c ÷ d)
  div-le-iff a b c d hb hd =
    let instance nzb = nzOf hb
        instance nzd = nzOf hd
        hbd = mul-pos hb hd
        invb = (1/_ b) ⦃ nzb ⦄
        invd = (1/_ d) ⦃ nzd ⦄
        hb-inv : invb * b ≡ 1ℚ
        hb-inv = *-inverseˡ b ⦃ nzb ⦄
        hd-inv : invd * d ≡ 1ℚ
        hd-inv = *-inverseˡ d ⦃ nzd ⦄
        hl : (a ÷ b) * (b * d) ≡ a * d
        hl = trans (solve 4 (λ va vb vd vi → (va :* vi) :* (vb :* vd) := (va :* vd) :* (vi :* vb))
                          refl a b d invb)
                   (trans (cong ((a * d) *_) hb-inv) (*-identityʳ _))
        hr : (c ÷ d) * (b * d) ≡ c * b
        hr = trans (solve 4 (λ vc vb vd vi → (vc :* vi) :* (vb :* vd) := (vc :* vb) :* (vi :* vd))
                          refl c b d invd)
                   (trans (cong ((c * b) *_) hd-inv) (*-identityʳ _))
        invbd = invb * invd
        hinvbd≥ = mul-nonneg (<⇒≤ (inv-pos hb)) (<⇒≤ (inv-pos hd))
        hl2 : (a * d) * invbd ≡ a ÷ b
        hl2 = trans (solve 4 (λ va vd vib vid → (va :* vd) :* (vib :* vid) := (va :* vib) :* (vid :* vd))
                           refl a d invb invd)
                    (trans (cong ((a * invb) *_) hd-inv) (*-identityʳ _))
        hr2 : (c * b) * invbd ≡ c ÷ d
        hr2 = trans (solve 4 (λ vc vb vib vid → (vc :* vb) :* (vib :* vid) := (vc :* vid) :* (vib :* vb))
                           refl c b invb invd)
                    (trans (cong ((c * invd) *_) hb-inv) (*-identityʳ _))
    in ( (λ h → subst (λ u → u ≤ c * b) hl (subst (λ v → (a ÷ b) * (b * d) ≤ v) hr
                  (*-monoʳ-≤-nonNeg (b * d) ⦃ nonNegative (<⇒≤ hbd) ⦄ h)))
       , (λ h → subst (λ u → u ≤ c ÷ d) hl2 (subst (λ v → (a * d) * invbd ≤ v) hr2
                  (*-monoʳ-≤-nonNeg invbd ⦃ nonNegative hinvbd≥ ⦄ h))) )

voigt-reuss-bracket :
  ∀ f1 f2 E1 E2 →
  0ℚ ≤ f1 → 0ℚ ≤ f2 → f1 + f2 ≡ 1ℚ →
  0ℚ < E1 → 0ℚ < E2 →
  (hpos : 0ℚ < reussDenom f1 f2 E1 E2) →
  reussMean f1 f2 E1 E2 hpos ≤ voigtMean f1 f2 E1 E2
voigt-reuss-bracket = reuss-le-voigt

hsDenom : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ
hsDenom f1 f2 K1 K2 α = α + three * reussDenom f1 f2 K1 K2

hsEffective : (f1 f2 K1 K2 α : ℚ) → ⦃ NonZero (hsDenom f1 f2 K1 K2 α) ⦄ → ℚ
hsEffective f1 f2 K1 K2 α =
  (f1 * K1 * (α + three * K2) + f2 * K2 * (α + three * K1)) ÷ hsDenom f1 f2 K1 K2 α

hsLower : (f1 f2 K1 K2 G1 : ℚ) → ⦃ NonZero (hsDenom f1 f2 K1 K2 (three * K1 + four * G1)) ⦄ → ℚ
hsLower f1 f2 K1 K2 G1 = hsEffective f1 f2 K1 K2 (three * K1 + four * G1)

hsUpper : (f1 f2 K1 K2 G2 : ℚ) → ⦃ NonZero (hsDenom f1 f2 K1 K2 (three * K2 + four * G2)) ⦄ → ℚ
hsUpper f1 f2 K1 K2 G2 = hsEffective f1 f2 K1 K2 (three * K2 + four * G2)

moriTanakaBulk : (f1 f2 K1 K2 G1 : ℚ) → ⦃ NonZero (hsDenom f1 f2 K1 K2 (three * K1 + four * G1)) ⦄ → ℚ
moriTanakaBulk f1 f2 K1 K2 G1 = hsLower f1 f2 K1 K2 G1

private
  hsDenom-pos : ∀ f1 f2 K1 K2 α →
    0ℚ ≤ f1 → 0ℚ ≤ f2 → f1 + f2 ≡ 1ℚ → 0ℚ < K1 → 0ℚ < K2 → 0ℚ ≤ α →
    0ℚ < hsDenom f1 f2 K1 K2 α
  hsDenom-pos f1 f2 K1 K2 α hf1 hf2 hsum hK1 hK2 hα =
    let hr = reussDenom-pos f1 f2 K1 K2 hf1 hf2 hsum hK1 hK2
        h3r = mul-pos 0<three hr
    in ≤-<-trans hα (subst (_< α + three * reussDenom f1 f2 K1 K2) (+-identityʳ α) (+-monoʳ-< α h3r))

  hsEffective-mono : ∀ f1 f2 K1 K2 α1 α2 →
    (hf1 : 0ℚ ≤ f1) → (hf2 : 0ℚ ≤ f2) → (hsum : f1 + f2 ≡ 1ℚ) →
    (hK1 : 0ℚ < K1) → (hK2 : 0ℚ < K2) → (hα1 : 0ℚ ≤ α1) → (hα12 : α1 ≤ α2) →
    let instance _ = nzOf (hsDenom-pos f1 f2 K1 K2 α1 hf1 hf2 hsum hK1 hK2 hα1)
        instance _ = nzOf (hsDenom-pos f1 f2 K1 K2 α2 hf1 hf2 hsum hK1 hK2 (≤-trans hα1 hα12))
    in hsEffective f1 f2 K1 K2 α1 ≤ hsEffective f1 f2 K1 K2 α2
  hsEffective-mono f1 f2 K1 K2 α1 α2 hf1 hf2 hsum hK1 hK2 hα1 hα12 =
    let hd1 = hsDenom-pos f1 f2 K1 K2 α1 hf1 hf2 hsum hK1 hK2 hα1
        hd2 = hsDenom-pos f1 f2 K1 K2 α2 hf1 hf2 hsum hK1 hK2 (≤-trans hα1 hα12)
        instance _ = nzOf hd1
        instance _ = nzOf hd2
        hf2eq : f2 ≡ 1ℚ - f1
        hf2eq = trans (solve 2 (λ x y → y := (x :+ y) :- x) refl f1 f2) (cong (_- f1) hsum)
        d1 = hsDenom f1 f2 K1 K2 α1
        d2 = hsDenom f1 f2 K1 K2 α2
        n1 = f1 * K1 * (α1 + three * K2) + f2 * K2 * (α1 + three * K1)
        n2 = f1 * K1 * (α2 + three * K2) + f2 * K2 * (α2 + three * K1)
        gap = three * f1 * f2 * ((K2 - K1) * (K2 - K1)) * (α2 - α1)
        hGap : n2 * d1 ≡ n1 * d2 + gap
        hGap = subst (λ vf2 →
          (f1 * K1 * (α2 + three * K2) + vf2 * K2 * (α2 + three * K1)) * (α1 + three * (f1 * K2 + vf2 * K1)) ≡
          (f1 * K1 * (α1 + three * K2) + vf2 * K2 * (α1 + three * K1)) * (α2 + three * (f1 * K2 + vf2 * K1)) +
          three * f1 * vf2 * ((K2 - K1) * (K2 - K1)) * (α2 - α1))
          (sym hf2eq)
          (solve 5 (λ vf1 vk1 vk2 va1 va2 →
            (vf1 :* vk1 :* (va2 :+ con three :* vk2) :+ (con 1ℚ :- vf1) :* vk2 :* (va2 :+ con three :* vk1))
              :* (va1 :+ con three :* (vf1 :* vk2 :+ (con 1ℚ :- vf1) :* vk1))
            := (vf1 :* vk1 :* (va1 :+ con three :* vk2) :+ (con 1ℚ :- vf1) :* vk2 :* (va1 :+ con three :* vk1))
              :* (va2 :+ con three :* (vf1 :* vk2 :+ (con 1ℚ :- vf1) :* vk1))
              :+ con three :* vf1 :* (con 1ℚ :- vf1) :* ((vk2 :- vk1) :* (vk2 :- vk1)) :* (va2 :- va1))
            refl f1 K1 K2 α1 α2)
        hGap≥ = mul-nonneg (mul-nonneg (mul-nonneg (mul-nonneg (<⇒≤ 0<three) hf1) hf2) (sq-nonneg (K2 - K1)))
                           (sub-nonneg hα12)
        hMul : n1 * d2 ≤ n2 * d1
        hMul = subst (n1 * d2 ≤_) (sym hGap)
                     (subst (_≤ n1 * d2 + gap) (+-identityʳ (n1 * d2)) (+-monoʳ-≤ (n1 * d2) hGap≥))
    in proj₂ (div-le-iff n1 d1 n2 d2 hd1 hd2) hMul

  hsEffective-zero-eq-reuss : ∀ f1 f2 K1 K2 →
    (hf1 : 0ℚ ≤ f1) → (hf2 : 0ℚ ≤ f2) → (hsum : f1 + f2 ≡ 1ℚ) →
    (hK1 : 0ℚ < K1) → (hK2 : 0ℚ < K2) →
    (hpos : 0ℚ < reussDenom f1 f2 K1 K2) →
    let instance _ = nzOf (hsDenom-pos f1 f2 K1 K2 0ℚ hf1 hf2 hsum hK1 hK2 ≤-refl)
    in hsEffective f1 f2 K1 K2 0ℚ ≡ reussMean f1 f2 K1 K2 hpos
  hsEffective-zero-eq-reuss f1 f2 K1 K2 hf1 hf2 hsum hK1 hK2 hpos =
    let hd0 = hsDenom-pos f1 f2 K1 K2 0ℚ hf1 hf2 hsum hK1 hK2 ≤-refl
        instance _ = nzOf hd0
        instance _ = nzOf hpos
        hf2eq : f2 ≡ 1ℚ - f1
        hf2eq = trans (solve 2 (λ x y → y := (x :+ y) :- x) refl f1 f2) (cong (_- f1) hsum)
        n0 = f1 * K1 * (0ℚ + three * K2) + f2 * K2 * (0ℚ + three * K1)
        d0 = hsDenom f1 f2 K1 K2 0ℚ
        dr = reussDenom f1 f2 K1 K2
        hCross : n0 * dr ≡ (K1 * K2) * d0
        hCross = subst (λ vf2 →
          (f1 * K1 * (0ℚ + three * K2) + vf2 * K2 * (0ℚ + three * K1)) * (f1 * K2 + vf2 * K1) ≡
          (K1 * K2) * (0ℚ + three * (f1 * K2 + vf2 * K1)))
          (sym hf2eq)
          (solve 3 (λ vf1 vk1 vk2 →
            (vf1 :* vk1 :* (con 0ℚ :+ con three :* vk2) :+ (con 1ℚ :- vf1) :* vk2 :* (con 0ℚ :+ con three :* vk1))
              :* (vf1 :* vk2 :+ (con 1ℚ :- vf1) :* vk1)
            := (vk1 :* vk2) :* (con 0ℚ :+ con three :* (vf1 :* vk2 :+ (con 1ℚ :- vf1) :* vk1)))
            refl f1 K1 K2)
    in ≤-antisym (proj₂ (div-le-iff n0 d0 (K1 * K2) dr hd0 hpos) (subst (n0 * dr ≤_) hCross ≤-refl))
                 (proj₂ (div-le-iff (K1 * K2) dr n0 d0 hpos hd0) (subst ((K1 * K2) * d0 ≤_) (sym hCross) ≤-refl))

  hsEffective-le-voigt : ∀ f1 f2 K1 K2 α →
    (hf1 : 0ℚ ≤ f1) → (hf2 : 0ℚ ≤ f2) → (hsum : f1 + f2 ≡ 1ℚ) →
    (hK1 : 0ℚ < K1) → (hK2 : 0ℚ < K2) → (hα : 0ℚ ≤ α) →
    let instance _ = nzOf (hsDenom-pos f1 f2 K1 K2 α hf1 hf2 hsum hK1 hK2 hα)
    in hsEffective f1 f2 K1 K2 α ≤ voigtMean f1 f2 K1 K2
  hsEffective-le-voigt f1 f2 K1 K2 α hf1 hf2 hsum hK1 hK2 hα =
    let hd = hsDenom-pos f1 f2 K1 K2 α hf1 hf2 hsum hK1 hK2 hα
        instance _ = nzOf hd
        instance _ = nzOf 0<1
        hf2eq : f2 ≡ 1ℚ - f1
        hf2eq = trans (solve 2 (λ x y → y := (x :+ y) :- x) refl f1 f2) (cong (_- f1) hsum)
        d = hsDenom f1 f2 K1 K2 α
        n = f1 * K1 * (α + three * K2) + f2 * K2 * (α + three * K1)
        v = voigtMean f1 f2 K1 K2
        gap = three * f1 * f2 * ((K2 - K1) * (K2 - K1))
        hGap : v * d ≡ n * 1ℚ + gap
        hGap = subst (λ vf2 →
          (f1 * K1 + vf2 * K2) * (α + three * (f1 * K2 + vf2 * K1)) ≡
          (f1 * K1 * (α + three * K2) + vf2 * K2 * (α + three * K1)) * 1ℚ +
          three * f1 * vf2 * ((K2 - K1) * (K2 - K1)))
          (sym hf2eq)
          (solve 4 (λ vf1 vk1 vk2 va →
            (vf1 :* vk1 :+ (con 1ℚ :- vf1) :* vk2) :* (va :+ con three :* (vf1 :* vk2 :+ (con 1ℚ :- vf1) :* vk1))
            := (vf1 :* vk1 :* (va :+ con three :* vk2) :+ (con 1ℚ :- vf1) :* vk2 :* (va :+ con three :* vk1)) :* con 1ℚ
              :+ con three :* vf1 :* (con 1ℚ :- vf1) :* ((vk2 :- vk1) :* (vk2 :- vk1)))
            refl f1 K1 K2 α)
        hGap≥ = mul-nonneg (mul-nonneg (mul-nonneg (<⇒≤ 0<three) hf1) hf2) (sq-nonneg (K2 - K1))
        hMul : n * 1ℚ ≤ v * d
        hMul = subst (n * 1ℚ ≤_) (sym hGap)
                     (subst (_≤ n * 1ℚ + gap) (+-identityʳ (n * 1ℚ)) (+-monoʳ-≤ (n * 1ℚ) hGap≥))
        hDiv : n ÷ d ≤ v ÷ 1ℚ
        hDiv = proj₂ (div-le-iff n d v 1ℚ hd 0<1) hMul
        hv1 : v ÷ 1ℚ ≡ v
        hv1 = *-identityʳ v
    in subst (n ÷ d ≤_) hv1 hDiv

hashin-shtrikman-within-voigt-reuss :
  ∀ f1 f2 K1 K2 G1 G2 →
  (hf1 : 0ℚ ≤ f1) → (hf2 : 0ℚ ≤ f2) → (hsum : f1 + f2 ≡ 1ℚ) →
  (hK1 : 0ℚ < K1) → (hK12 : K1 ≤ K2) → (hG1 : 0ℚ < G1) → (hG12 : G1 ≤ G2) →
  (hpos : 0ℚ < reussDenom f1 f2 K1 K2) →
  let hK2 = <-≤-trans hK1 hK12
      hα1 = subst (_≤ three * K1 + four * G1) (+-identityʳ 0ℚ)
                  (+-mono-≤ (mul-nonneg (<⇒≤ 0<three) (<⇒≤ hK1)) (mul-nonneg (<⇒≤ 0<four) (<⇒≤ hG1)))
      hα2 = subst (_≤ three * K2 + four * G2) (+-identityʳ 0ℚ)
                  (+-mono-≤ (mul-nonneg (<⇒≤ 0<three) (<⇒≤ hK2)) (mul-nonneg (<⇒≤ 0<four) (<⇒≤ (<-≤-trans hG1 hG12))))
      instance _ = nzOf (hsDenom-pos f1 f2 K1 K2 (three * K1 + four * G1) hf1 hf2 hsum hK1 hK2 hα1)
      instance _ = nzOf (hsDenom-pos f1 f2 K1 K2 (three * K2 + four * G2) hf1 hf2 hsum hK1 hK2 hα2)
  in
  (reussMean f1 f2 K1 K2 hpos ≤ hsLower f1 f2 K1 K2 G1) ×
  (hsLower f1 f2 K1 K2 G1 ≤ hsUpper f1 f2 K1 K2 G2) ×
  (hsUpper f1 f2 K1 K2 G2 ≤ voigtMean f1 f2 K1 K2)
hashin-shtrikman-within-voigt-reuss f1 f2 K1 K2 G1 G2 hf1 hf2 hsum hK1 hK12 hG1 hG12 hpos =
  let hK2 = <-≤-trans hK1 hK12
      hα1 = subst (_≤ three * K1 + four * G1) (+-identityʳ 0ℚ)
                  (+-mono-≤ (mul-nonneg (<⇒≤ 0<three) (<⇒≤ hK1)) (mul-nonneg (<⇒≤ 0<four) (<⇒≤ hG1)))
      hα2 = subst (_≤ three * K2 + four * G2) (+-identityʳ 0ℚ)
                  (+-mono-≤ (mul-nonneg (<⇒≤ 0<three) (<⇒≤ hK2)) (mul-nonneg (<⇒≤ 0<four) (<⇒≤ (<-≤-trans hG1 hG12))))
      hα12 : three * K1 + four * G1 ≤ three * K2 + four * G2
      hα12 = +-mono-≤ (*-monoˡ-≤-nonNeg three ⦃ nonNegative (<⇒≤ 0<three) ⦄ hK12)
                      (*-monoˡ-≤-nonNeg four ⦃ nonNegative (<⇒≤ 0<four) ⦄ hG12)
      instance _ = nzOf (hsDenom-pos f1 f2 K1 K2 0ℚ hf1 hf2 hsum hK1 hK2 ≤-refl)
      instance _ = nzOf (hsDenom-pos f1 f2 K1 K2 (three * K1 + four * G1) hf1 hf2 hsum hK1 hK2 hα1)
      instance _ = nzOf (hsDenom-pos f1 f2 K1 K2 (three * K2 + four * G2) hf1 hf2 hsum hK1 hK2 hα2)
      hEq0 = hsEffective-zero-eq-reuss f1 f2 K1 K2 hf1 hf2 hsum hK1 hK2 hpos
  in ( subst (_≤ hsLower f1 f2 K1 K2 G1) hEq0 (hsEffective-mono f1 f2 K1 K2 0ℚ (three * K1 + four * G1) hf1 hf2 hsum hK1 hK2 ≤-refl hα1)
     , hsEffective-mono f1 f2 K1 K2 (three * K1 + four * G1) (three * K2 + four * G2) hf1 hf2 hsum hK1 hK2 hα1 hα12
     , hsEffective-le-voigt f1 f2 K1 K2 (three * K2 + four * G2) hf1 hf2 hsum hK1 hK2 hα2 )

mori-tanaka-bounds :
  ∀ f1 f2 K1 K2 G1 G2 →
  (hf1 : 0ℚ ≤ f1) → (hf2 : 0ℚ ≤ f2) → (hsum : f1 + f2 ≡ 1ℚ) →
  (hK1 : 0ℚ < K1) → (hK12 : K1 ≤ K2) → (hG1 : 0ℚ < G1) → (hG12 : G1 ≤ G2) →
  (hpos : 0ℚ < reussDenom f1 f2 K1 K2) →
  let hK2 = <-≤-trans hK1 hK12
      hα1 = subst (_≤ three * K1 + four * G1) (+-identityʳ 0ℚ)
                  (+-mono-≤ (mul-nonneg (<⇒≤ 0<three) (<⇒≤ hK1)) (mul-nonneg (<⇒≤ 0<four) (<⇒≤ hG1)))
      instance _ = nzOf (hsDenom-pos f1 f2 K1 K2 (three * K1 + four * G1) hf1 hf2 hsum hK1 hK2 hα1)
  in
  (moriTanakaBulk f1 f2 K1 K2 G1 ≡ hsLower f1 f2 K1 K2 G1) ×
  (reussMean f1 f2 K1 K2 hpos ≤ moriTanakaBulk f1 f2 K1 K2 G1) ×
  (moriTanakaBulk f1 f2 K1 K2 G1 ≤ voigtMean f1 f2 K1 K2)
mori-tanaka-bounds f1 f2 K1 K2 G1 G2 hf1 hf2 hsum hK1 hK12 hG1 hG12 hpos =
  let (h1 , h2 , h3) = hashin-shtrikman-within-voigt-reuss f1 f2 K1 K2 G1 G2 hf1 hf2 hsum hK1 hK12 hG1 hG12 hpos
  in (refl , h1 , ≤-trans h2 h3)

qPow : ℚ → ℕ → ℚ
qPow _ zero = 1ℚ
qPow x (suc k) = x * qPow x k

qPow-pos : ∀ x p → 0ℚ < x → 0ℚ < qPow x p
qPow-pos _ zero _ = 0<1
qPow-pos x (suc k) hx = mul-pos hx (qPow-pos x k hx)

qPow-mono : ∀ x y p → 0ℚ ≤ x → x ≤ y → qPow x p ≤ qPow y p
qPow-mono x y zero _ _ = ≤-refl
qPow-mono x y (suc k) hx hxy =
  let hxk = qPow-nonneg x k hx
      hy = ≤-trans hx hxy
      h1 = *-monoʳ-≤-nonNeg (qPow x k) ⦃ nonNegative hxk ⦄ hxy
      h2 = *-monoˡ-≤-nonNeg y ⦃ nonNegative hy ⦄ (qPow-mono x y k hx hxy)
  in ≤-trans h1 h2
  where
    qPow-nonneg : ∀ z n → 0ℚ ≤ z → 0ℚ ≤ qPow z n
    qPow-nonneg _ zero _ = <⇒≤ 0<1
    qPow-nonneg z (suc n) hz = mul-nonneg hz (qPow-nonneg z n hz)

ashby-exact-order :
  ∀ E1 E2 ρ1 ρ2 p →
  (hρ1 : 0ℚ < ρ1) → (hρ2 : 0ℚ < ρ2) →
  let instance _ = nzOf (qPow-pos ρ1 p hρ1)
      instance _ = nzOf (qPow-pos ρ2 p hρ2)
  in
  ((E1 ÷ qPow ρ1 p ≤ E2 ÷ qPow ρ2 p → E1 * qPow ρ2 p ≤ E2 * qPow ρ1 p) ×
   (E1 * qPow ρ2 p ≤ E2 * qPow ρ1 p → E1 ÷ qPow ρ1 p ≤ E2 ÷ qPow ρ2 p)) ×
  (0ℚ ≤ E1 → E1 ≤ E2 → ρ2 ≤ ρ1 → E1 ÷ qPow ρ1 p ≤ E2 ÷ qPow ρ2 p)
ashby-exact-order E1 E2 ρ1 ρ2 p hρ1 hρ2 =
  let hp1 = qPow-pos ρ1 p hρ1
      hp2 = qPow-pos ρ2 p hρ2
      instance _ = nzOf hp1
      instance _ = nzOf hp2
      hIff = div-le-iff E1 (qPow ρ1 p) E2 (qPow ρ2 p) hp1 hp2
  in ( hIff
     , λ hE1 hE12 hρ21 →
         proj₂ hIff
           (≤-trans (*-monoˡ-≤-nonNeg E1 ⦃ nonNegative hE1 ⦄ (qPow-mono ρ2 ρ1 p (<⇒≤ hρ2) hρ21))
                    (*-monoʳ-≤-nonNeg (qPow ρ1 p) ⦃ nonNegative (<⇒≤ hp1) ⦄ hE12)) )
