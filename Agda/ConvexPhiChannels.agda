-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- ConvexPhiChannels — multi-channel convex dissipation, passive inequality
-- balance, supplied-power inequality balance, and Prony viscoelastic arms,
-- all closed through the passive .transition route of SecondLaw
-- (twin of Lean/ConvexPhiChannels.lean and Coq/ConvexPhiChannels.v).
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module ConvexPhiChannels where

open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; ½; _≤_; _+_; _*_; _-_; -_; nonNegative)
open import Data.Rational.Properties using (≤-refl; ≤-trans; ≤-total; <⇒≤; positive⁻¹;
  +-mono-≤; +-monoˡ-≤; +-monoʳ-≤; +-identityˡ; +-identityʳ; *-monoˡ-≤-nonNeg; *-zeroʳ; neg-antimono-≤)
open import Data.Rational.Solver using (module +-*-Solver)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; subst₂)

open import Concrete.Gate using (ThermodynamicState)
open import Process using (SecondLaw; transition; thermodynamic)
open import Convex.PassiveRoute using (MassBall; passive-inequality-secondLaw;
  GsmDissipationPotential; dissipationPower; convex-phi-dissipation-nonneg)

open ThermodynamicState using (free-energy)
open +-*-Solver

private
  half : ℚ
  half = ½

  0≤half : 0ℚ ≤ half
  0≤half = <⇒≤ (positive⁻¹ ½)

  mul-nonneg : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  mul-nonneg {a} {b} ha hb = subst (_≤ a * b) (*-zeroʳ a) (*-monoˡ-≤-nonNeg a ⦃ nonNegative ha ⦄ hb)

  q-sq-nonneg : ∀ x → 0ℚ ≤ x * x
  q-sq-nonneg x with ≤-total 0ℚ x
  ... | inj₁ 0≤x = mul-nonneg 0≤x 0≤x
  ... | inj₂ x≤0 = subst (0ℚ ≤_) (sq-neg x) (mul-nonneg (neg-antimono-≤ x≤0) (neg-antimono-≤ x≤0))
    where
      sq-neg : ∀ z → (- z) * (- z) ≡ z * z
      sq-neg = solve 1 (λ z → (:- z) :* (:- z) := z :* z) refl

  add-nonneg : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
  add-nonneg {a} {b} ha hb = subst (_≤ a + b) (+-identityˡ 0ℚ) (+-mono-≤ ha hb)

------------------------------------------------------------------------
-- Multi-channel convex dissipation
------------------------------------------------------------------------

-- Total dissipation power across a finite list of (channel, rate) pairs.
multiDissipationPower : List (GsmDissipationPotential × ℚ) → ℚ
multiDissipationPower []              = 0ℚ
multiDissipationPower ((P , x) ∷ xs)  = dissipationPower P x + multiDissipationPower xs

-- Every channel is convex, non-negative and pinned at zero, so total power is non-negative.
multi-dissipation-nonneg : ∀ chs → 0ℚ ≤ multiDissipationPower chs
multi-dissipation-nonneg []             = ≤-refl
multi-dissipation-nonneg ((P , x) ∷ xs) =
  add-nonneg (convex-phi-dissipation-nonneg P x) (multi-dissipation-nonneg xs)

------------------------------------------------------------------------
-- Passive and supplied inequality balances
------------------------------------------------------------------------

-- Passive inequality energy balance: Δψ + D ≤ 0 with D ≥ 0 and mass condition.
record PassiveGsmEnergyInequality (D : ℚ) (old new : ThermodynamicState) : Set where
  field
    mass    : MassBall old new
    dNonneg : 0ℚ ≤ D
    balance : (free-energy new - free-energy old) + D ≤ 0ℚ

open PassiveGsmEnergyInequality

-- The passive inequality balance is a .transition instance of the second law.
inequality-secondLaw : ∀ {D old new} → PassiveGsmEnergyInequality D old new →
  SecondLaw transition (thermodynamic old new)
inequality-secondLaw h = passive-inequality-secondLaw (mass h) (dNonneg h) (balance h)

-- Supplied power P with Δψ + D ≤ P and P ≤ D still descends: dissipation covers supply.
supplied-inequality-secondLaw : ∀ {D P old new} →
  MassBall old new →
  (free-energy new - free-energy old) + D ≤ P →
  P ≤ D →
  SecondLaw transition (thermodynamic old new)
supplied-inequality-secondLaw {D} {P} {old} {new} hm hb hcover =
  passive-inequality-secondLaw {0ℚ} hm ≤-refl step
  where
    h1 : (free-energy new - free-energy old) + D ≤ D
    h1 = ≤-trans hb hcover
    e₁ : ∀ a b d → (b - a) + d + (- d) ≡ (b - a) + 0ℚ
    e₁ = solve 3 (λ a b d → (b :- a) :+ d :+ (:- d) := (b :- a) :+ con 0ℚ) refl
    e₂ : ∀ d → d + (- d) ≡ 0ℚ
    e₂ = solve 1 (λ d → d :+ (:- d) := con 0ℚ) refl
    step : (free-energy new - free-energy old) + 0ℚ ≤ 0ℚ
    step = subst₂ _≤_ (e₁ (free-energy old) (free-energy new) D) (e₂ D) (+-monoˡ-≤ (- D) h1)

-- Several convex dissipation channels under the passive inequality balance satisfy SecondLaw.
multi-secondLaw : ∀ chs {old new} →
  MassBall old new →
  (free-energy new - free-energy old) + multiDissipationPower chs ≤ 0ℚ →
  SecondLaw transition (thermodynamic old new)
multi-secondLaw chs hm hb =
  inequality-secondLaw (record { mass = hm ; dNonneg = multi-dissipation-nonneg chs ; balance = hb })

------------------------------------------------------------------------
-- Prony viscoelastic arms
------------------------------------------------------------------------

-- One Maxwell (Prony) arm with modulus E ≥ 0 and relaxation time τ ≥ 0:
-- viscosity η = E·τ and φ(x) = ½·η·x².
pronyPotential : ∀ E τ → 0ℚ ≤ E → 0ℚ ≤ τ → GsmDissipationPotential
pronyPotential E τ hE hτ = record
  { φ        = λ x → half * (E * τ) * (x * x)
  ; dφ       = λ x → (E * τ) * x
  ; support  = supp
  ; φ-nonneg = λ x → mul-nonneg (mul-nonneg 0≤half (mul-nonneg hE hτ)) (q-sq-nonneg x)
  ; φ-zero   = z0 (E * τ)
  }
  where
    z0 : ∀ η → half * η * (0ℚ * 0ℚ) ≡ 0ℚ
    z0 = solve 1 (λ η → con half :* η :* (con 0ℚ :* con 0ℚ) := con 0ℚ) refl

    alg : ∀ η x y → half * η * (x * x) + (η * x) * (y - x) + half * η * ((y - x) * (y - x)) ≡ half * η * (y * y)
    alg = solve 3 (λ η x y →
      con half :* η :* (x :* x) :+ (η :* x) :* (y :- x) :+ con half :* η :* ((y :- x) :* (y :- x))
      := con half :* η :* (y :* y)) refl

    supp : ∀ x y → half * (E * τ) * (x * x) + ((E * τ) * x) * (y - x) ≤ half * (E * τ) * (y * y)
    supp x y = subst₂ _≤_ (+-identityʳ lhs) (alg (E * τ) x y) (+-monoʳ-≤ lhs hdiff)
      where
        lhs : ℚ
        lhs = half * (E * τ) * (x * x) + ((E * τ) * x) * (y - x)
        hdiff : 0ℚ ≤ half * (E * τ) * ((y - x) * (y - x))
        hdiff = mul-nonneg (mul-nonneg 0≤half (mul-nonneg hE hτ)) (q-sq-nonneg (y - x))

-- The arm's dissipation power is E·τ·x².
prony-dissipationPower-eq : ∀ E τ (hE : 0ℚ ≤ E) (hτ : 0ℚ ≤ τ) x →
  dissipationPower (pronyPotential E τ hE hτ) x ≡ E * τ * (x * x)
prony-dissipationPower-eq E τ hE hτ x = e E τ x
  where
    e : ∀ a b z → z * ((a * b) * z) ≡ a * b * (z * z)
    e = solve 3 (λ a b z → z :* ((a :* b) :* z) := a :* b :* (z :* z)) refl

-- Total Prony dissipation power over a finite list of (E, τ, x) arms.
pronyDissipationPower : List (ℚ × ℚ × ℚ) → ℚ
pronyDissipationPower []                   = 0ℚ
pronyDissipationPower ((E , τ , x) ∷ rest) = E * τ * (x * x) + pronyDissipationPower rest

-- Prony dissipation is non-negative: ∑ᵢ Eᵢ·τᵢ·xᵢ² ≥ 0 for Eᵢ ≥ 0, τᵢ ≥ 0.
prony-dissipation-nonneg : ∀ arms →
  All (λ a → (0ℚ ≤ proj₁ a) × (0ℚ ≤ proj₁ (proj₂ a))) arms →
  0ℚ ≤ pronyDissipationPower arms
prony-dissipation-nonneg []                   []               = ≤-refl
prony-dissipation-nonneg ((E , τ , x) ∷ rest) ((hE , hτ) ∷ hs) =
  add-nonneg
    (subst (0ℚ ≤_) (prony-dissipationPower-eq E τ hE hτ x)
      (convex-phi-dissipation-nonneg (pronyPotential E τ hE hτ) x))
    (prony-dissipation-nonneg rest hs)

-- A viscoelastic step with Prony arms under the passive inequality balance satisfies SecondLaw.
prony-secondLaw : ∀ arms {old new} →
  All (λ a → (0ℚ ≤ proj₁ a) × (0ℚ ≤ proj₁ (proj₂ a))) arms →
  MassBall old new →
  (free-energy new - free-energy old) + pronyDissipationPower arms ≤ 0ℚ →
  SecondLaw transition (thermodynamic old new)
prony-secondLaw arms hs hm hb =
  inequality-secondLaw (record { mass = hm ; dNonneg = prony-dissipation-nonneg arms hs ; balance = hb })
