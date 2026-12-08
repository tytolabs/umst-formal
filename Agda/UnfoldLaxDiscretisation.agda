-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- UMST-Formal: UnfoldLaxDiscretisation.agda
--
-- Twin of Lean/UnfoldLaxDiscretisation.lean and Coq/UnfoldLaxDiscretisation.v
-- over exact rationals: costed lax discretisation functor D_h (laws L4, L5, F9).
-- Checked under --safe with zero postulates.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module UnfoldLaxDiscretisation where

open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; _+_; _-_; _≤_; _<_; ∣_∣)
open import Data.Rational.Properties
  using (≤-refl; ≤-trans; ≤-<-trans; +-mono-≤; +-identityʳ;
         ∣p+q∣≤∣p∣+∣q∣; ∣-p∣≡∣p∣)
open import Data.Rational.Solver using (module +-*-Solver)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)

open +-*-Solver

record DiscretisationGrade : Set where
  constructor mkGrade
  field
    approxErr      : ℚ
    landauerFloor  : ℚ
    measuredEnergy : ℚ
    infoBits       : ℚ

open DiscretisationGrade public

HonestGrade : DiscretisationGrade → Set
HonestGrade g =
  (0ℚ ≤ approxErr g) ×
  (0ℚ ≤ landauerFloor g) ×
  (0ℚ ≤ infoBits g) ×
  (landauerFloor g ≤ measuredEnergy g)

composeGrade : DiscretisationGrade → DiscretisationGrade → ℚ → DiscretisationGrade
composeGrade g₁ g₂ d = mkGrade
  (approxErr g₁ + approxErr g₂ + d)
  (landauerFloor g₁ + landauerFloor g₂)
  (measuredEnergy g₁ + measuredEnergy g₂)
  (infoBits g₁ + infoBits g₂)

addGrade : DiscretisationGrade → DiscretisationGrade → DiscretisationGrade
addGrade g₁ g₂ = composeGrade g₁ g₂ 0ℚ

private
  add-nonneg : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
  add-nonneg {a} {b} ha hb = subst (_≤ a + b) (+-identityʳ 0ℚ) (+-mono-≤ ha hb)

  mkGrade-eq : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂} →
    a₁ ≡ a₂ → b₁ ≡ b₂ → c₁ ≡ c₂ → d₁ ≡ d₂ →
    mkGrade a₁ b₁ c₁ d₁ ≡ mkGrade a₂ b₂ c₂ d₂
  mkGrade-eq refl refl refl refl = refl

lax-compose-assoc : ∀ g₁ g₂ g₃ d₁ d₂ →
  composeGrade (composeGrade g₁ g₂ d₁) g₃ d₂ ≡
  composeGrade g₁ (composeGrade g₂ g₃ d₂) d₁
lax-compose-assoc g₁ g₂ g₃ d₁ d₂ =
  mkGrade-eq
    (solve 5 (λ a b c x y → (a :+ b :+ x) :+ c :+ y := a :+ (b :+ c :+ y) :+ x)
      refl (approxErr g₁) (approxErr g₂) (approxErr g₃) d₁ d₂)
    (solve 3 (λ a b c → (a :+ b) :+ c := a :+ (b :+ c))
      refl (landauerFloor g₁) (landauerFloor g₂) (landauerFloor g₃))
    (solve 3 (λ a b c → (a :+ b) :+ c := a :+ (b :+ c))
      refl (measuredEnergy g₁) (measuredEnergy g₂) (measuredEnergy g₃))
    (solve 3 (λ a b c → (a :+ b) :+ c := a :+ (b :+ c))
      refl (infoBits g₁) (infoBits g₂) (infoBits g₃))

lax-grade-honest-compose : ∀ g₁ g₂ d →
  HonestGrade g₁ → HonestGrade g₂ → 0ℚ ≤ d →
  HonestGrade (composeGrade g₁ g₂ d)
lax-grade-honest-compose g₁ g₂ d (he₁ , hf₁ , hi₁ , hs₁) (he₂ , hf₂ , hi₂ , hs₂) hd =
  add-nonneg (add-nonneg he₁ he₂) hd ,
  add-nonneg hf₁ hf₂ ,
  add-nonneg hi₁ hi₂ ,
  +-mono-≤ hs₁ hs₂

lax-defect-bound : ∀ g₁ g₂ d tol₁ tol₂ tol-d →
  approxErr g₁ ≤ tol₁ →
  approxErr g₂ ≤ tol₂ →
  d ≤ tol-d →
  approxErr (composeGrade g₁ g₂ d) ≤ tol₁ + tol₂ + tol-d
lax-defect-bound g₁ g₂ d tol₁ tol₂ tol-d h₁ h₂ hd =
  +-mono-≤ (+-mono-≤ h₁ h₂) hd

refinement-commutes-within-tolerance : ∀ y-true y-h y-half eps-h eps-half →
  ∣ y-h - y-true ∣ ≤ eps-h →
  ∣ y-half - y-true ∣ ≤ eps-half →
  ∣ y-h - y-half ∣ ≤ eps-h + eps-half
refinement-commutes-within-tolerance y-true y-h y-half eps-h eps-half h₁ h₂ =
  let split-eq : y-h - y-half ≡ (y-h - y-true) + (y-true - y-half)
      split-eq = solve 3 (λ a b c → b :- c := (b :- a) :+ (a :- c)) refl y-true y-h y-half
      h2' : ∣ y-true - y-half ∣ ≤ eps-half
      h2' = subst (_≤ eps-half)
              (trans (sym (∣-p∣≡∣p∣ (y-half - y-true)))
                     (cong ∣_∣ (solve 2 (λ a b → :- (b :- a) := a :- b) refl y-true y-half)))
              h₂
  in subst (_≤ eps-h + eps-half) (cong ∣_∣ (sym split-eq))
       (≤-trans (∣p+q∣≤∣p∣+∣q∣ (y-h - y-true) (y-true - y-half)) (+-mono-≤ h₁ h2'))

discretised-selection-descends : ∀ F-src F-tgt g →
  HonestGrade g →
  F-tgt + measuredEnergy g + approxErr g < F-src →
  F-tgt < F-src
discretised-selection-descends F-src F-tgt g (herr , hfl , _ , hhon) hwin =
  let hmeas : 0ℚ ≤ measuredEnergy g
      hmeas = ≤-trans hfl hhon
      hcost : 0ℚ ≤ measuredEnergy g + approxErr g
      hcost = add-nonneg hmeas herr
      hstep : F-tgt ≤ F-tgt + measuredEnergy g + approxErr g
      hstep = subst₂ _≤_
        (solve 1 (λ x → x :+ con 0ℚ := x) refl F-tgt)
        (solve 3 (λ x m e → x :+ (m :+ e) := x :+ m :+ e) refl F-tgt (measuredEnergy g) (approxErr g))
        (+-mono-≤ (≤-refl {F-tgt}) hcost)
  in ≤-<-trans hstep hwin

event-ledger-order-free : ∀ g₁ g₂ →
  addGrade g₁ g₂ ≡ addGrade g₂ g₁
event-ledger-order-free g₁ g₂ =
  mkGrade-eq
    (solve 2 (λ a b → a :+ b :+ con 0ℚ := b :+ a :+ con 0ℚ) refl (approxErr g₁) (approxErr g₂))
    (solve 2 (λ a b → a :+ b := b :+ a) refl (landauerFloor g₁) (landauerFloor g₂))
    (solve 2 (λ a b → a :+ b := b :+ a) refl (measuredEnergy g₁) (measuredEnergy g₂))
    (solve 2 (λ a b → a :+ b := b :+ a) refl (infoBits g₁) (infoBits g₂))
