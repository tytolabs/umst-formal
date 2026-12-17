-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- ThermalShift (FORMAL-THERMAL-SHIFT-PRESERVES-PASSIVITY) — twin of
-- Lean/ThermalShift.lean and Coq/ThermalShift.v. Checked with --safe.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module ThermalShift where

open import Data.List using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Rational as ℚ
  using (ℚ; 0ℚ; _+_; _*_; _-_; -_; _≤_; _<_; _<?_; nonNegative)
open import Data.Rational.Properties as ℚP
  using (≤-refl; ≤-total; <⇒≤; <-irrefl; ≤-<-trans; +-mono-≤; +-identityʳ;
         *-monoˡ-≤-nonNeg; *-zeroʳ; +-inverseʳ)
open import Data.Rational.Solver using (module +-*-Solver)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)
open import Relation.Nullary using (yes; no)

open +-*-Solver

private
  mul-nonneg : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  mul-nonneg {a} {b} ha hb =
    subst (_≤ a * b) (*-zeroʳ a) (*-monoˡ-≤-nonNeg a ⦃ nonNegative ha ⦄ hb)

  sub-nonneg : ∀ {p q} → p ≤ q → 0ℚ ≤ q - p
  sub-nonneg {p} {q} hpq = subst (_≤ q - p) (+-inverseʳ p) (ℚP.+-monoˡ-≤ (- p) hpq)

  sq-nonneg : ∀ x → 0ℚ ≤ x * x
  sq-nonneg x with ≤-total x 0ℚ
  ... | inj₁ hx0 =
        let hnx : 0ℚ ≤ - x
            hnx = subst (0ℚ ≤_) (solve 1 (λ v → con 0ℚ :- v := :- v) refl x) (sub-nonneg hx0)
        in subst (0ℚ ≤_) (solve 1 (λ v → (:- v) :* (:- v) := v :* v) refl x) (mul-nonneg hnx hnx)
  ... | inj₂ h0x = mul-nonneg h0x h0x

record PronyArm : Set where
  constructor mkPronyArm
  field
    modulus : ℚ
    tau     : ℚ

open PronyArm public

data ShiftResult (A : Set) : Set where
  shifted : A → ShiftResult A
  refused : ShiftResult A

armViscosity : PronyArm → ℚ
armViscosity arm = modulus arm * tau arm

shiftArm : ℚ → PronyArm → PronyArm
shiftArm aT arm = mkPronyArm (modulus arm) (tau arm * aT)

applyThermalShift : ℚ → List PronyArm → ShiftResult (List PronyArm)
applyThermalShift aT arms with 0ℚ <? aT
... | yes _ = shifted (map (shiftArm aT) arms)
... | no _  = refused

armDissipation : PronyArm → ℚ → ℚ
armDissipation arm r = armViscosity arm * (r * r)

pronyDissipation : List (PronyArm × ℚ) → ℚ
pronyDissipation [] = 0ℚ
pronyDissipation ((arm , r) ∷ rest) = armDissipation arm r + pronyDissipation rest

shift-arm-viscosity-nonneg :
  ∀ aT arm → 0ℚ < aT → 0ℚ ≤ modulus arm → 0ℚ ≤ tau arm →
  0ℚ ≤ armViscosity (shiftArm aT arm)
shift-arm-viscosity-nonneg aT arm haT hE hTau =
  mul-nonneg hE (mul-nonneg hTau (<⇒≤ haT))

shift-arm-viscosity-scales :
  ∀ aT arm → armViscosity (shiftArm aT arm) ≡ aT * armViscosity arm
shift-arm-viscosity-scales aT arm =
  solve 3 (λ va ve vt → ve :* (vt :* va) := va :* (ve :* vt)) refl aT (modulus arm) (tau arm)

shift-prony-dissipation-nonneg :
  ∀ aT → 0ℚ < aT →
  ∀ pairs → (∀ p → p ∈ pairs → (0ℚ ≤ modulus (proj₁ p)) × (0ℚ ≤ tau (proj₁ p))) →
  0ℚ ≤ pronyDissipation (map (λ p → (shiftArm aT (proj₁ p) , proj₂ p)) pairs)
shift-prony-dissipation-nonneg aT haT [] _ = ≤-refl
shift-prony-dissipation-nonneg aT haT ((arm , r) ∷ rest) hPass =
  let (hE , hTau) = hPass (arm , r) (here refl)
      hHead = mul-nonneg (shift-arm-viscosity-nonneg aT arm haT hE hTau) (sq-nonneg r)
      hTail = shift-prony-dissipation-nonneg aT haT rest (λ p hp → hPass p (there hp))
  in subst (λ u → u ≤ armDissipation (shiftArm aT arm) r + pronyDissipation (map (λ p → (shiftArm aT (proj₁ p) , proj₂ p)) rest)) (+-identityʳ 0ℚ) (+-mono-≤ hHead hTail)

nonpositive-shift-refused :
  ∀ aT arms → aT ≤ 0ℚ → applyThermalShift aT arms ≡ refused
nonpositive-shift-refused aT arms hLe with 0ℚ <? aT
... | yes hGt = ⊥-elim (<-irrefl refl (≤-<-trans hLe hGt))
      where open import Data.Empty using (⊥-elim)
... | no _ = refl
