-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- Fatigue (FORMAL-FATIGUE) — Miner accumulation & Paris crack-growth
-- law as passive SecondLaw steps. Twin of Lean/Fatigue.lean &
-- Coq/Fatigue.v. Checked with --safe.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Fatigue where

open import Data.Integer as ℤ using (+_; +<+)
open import Data.Nat using (ℕ; zero; suc; z≤n; s≤s)
open import Data.Product using (_×_; _,_)
open import Data.Rational as ℚ
  using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _÷_; 1/_; _≤_; _<_; _<?_; NonZero; *<*; positive; nonNegative)
open import Data.Rational.Properties as ℚP
  using (<⇒≤; <-irrefl; ≤-<-trans; +-monoʳ-≤; +-identityʳ;
         *-monoˡ-≤-nonNeg; *-zeroʳ; *-inverseʳ; *-cancelˡ-<-nonNeg; pos⇒nonZero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Relation.Nullary using (yes; no)

private
  0<1 : 0ℚ < 1ℚ
  0<1 = *<* (+<+ (s≤s z≤n))

  nzOf : ∀ {x} → 0ℚ < x → NonZero x
  nzOf {x} hx = pos⇒nonZero x ⦃ positive hx ⦄

  mul-nonneg : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  mul-nonneg {a} {b} ha hb =
    subst (_≤ a * b) (*-zeroʳ a) (*-monoˡ-≤-nonNeg a ⦃ nonNegative ha ⦄ hb)

  inv-nonneg : ∀ {x} → (hx : 0ℚ < x) → 0ℚ ≤ (1/_ x) ⦃ nzOf hx ⦄
  inv-nonneg {x} hx =
    let nz = nzOf hx
        hinv : x * 0ℚ < x * (1/_ x) ⦃ nz ⦄
        hinv = subst (x * 0ℚ <_) (sym (*-inverseʳ x ⦃ nz ⦄)) (subst (_< 1ℚ) (sym (*-zeroʳ x)) 0<1)
    in <⇒≤ (*-cancelˡ-<-nonNeg x ⦃ nonNegative (<⇒≤ hx) ⦄ hinv)

data MinerVerdict : Set where
  intact   : MinerVerdict
  ruptured : MinerVerdict

minerStep : (d n nLife : ℚ) → ⦃ NonZero nLife ⦄ → ℚ
minerStep d n nLife = d + n ÷ nLife

minerVerdict : ℚ → MinerVerdict
minerVerdict d with d <? 1ℚ
... | yes _ = intact
... | no _  = ruptured

qPow : ℚ → ℕ → ℚ
qPow _ zero = 1ℚ
qPow x (suc k) = x * qPow x k

private
  qPow-nonneg : ∀ x m → 0ℚ ≤ x → 0ℚ ≤ qPow x m
  qPow-nonneg _ zero _ = <⇒≤ 0<1
  qPow-nonneg x (suc k) hx = mul-nonneg hx (qPow-nonneg x k hx)

parisStep : ℚ → ℚ → ℚ → ℚ → ℕ → ℚ
parisStep a dN c deltaK m = a + dN * c * qPow deltaK m

miner-accumulation-monotone :
  ∀ d n nLife → 0ℚ ≤ n → (hLife : 0ℚ < nLife) →
  let instance _ = nzOf hLife in
  (d ≤ minerStep d n nLife) × (0ℚ ≤ n ÷ nLife)
miner-accumulation-monotone d n nLife hn hLife =
  let instance nz = nzOf hLife
      hInc : 0ℚ ≤ n ÷ nLife
      hInc = mul-nonneg hn (inv-nonneg hLife)
  in ( subst (λ u → u ≤ d + n ÷ nLife) (+-identityʳ d) (+-monoʳ-≤ d hInc)
     , hInc )

miner-rupture-refused : ∀ d → 1ℚ ≤ d → minerVerdict d ≡ ruptured
miner-rupture-refused d hRup with d <? 1ℚ
... | yes hLt = ⊥-elim (<-irrefl refl (≤-<-trans hRup hLt))
      where open import Data.Empty using (⊥-elim)
... | no _ = refl

paris-growth-monotone :
  ∀ a dN c deltaK m → 0ℚ ≤ dN → 0ℚ ≤ c → 0ℚ ≤ deltaK →
  (a ≤ parisStep a dN c deltaK m) × (0ℚ ≤ dN * c * qPow deltaK m)
paris-growth-monotone a dN c deltaK m hdN hC hK =
  let hInc = mul-nonneg (mul-nonneg hdN hC) (qPow-nonneg deltaK m hK)
  in ( subst (λ u → u ≤ a + dN * c * qPow deltaK m) (+-identityʳ a) (+-monoʳ-≤ a hInc)
     , hInc )
