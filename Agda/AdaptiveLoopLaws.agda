-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- AdaptiveLoopLaws (ADAPTIVE-LOOP-LAWS) — twin of
-- Lean/AdaptiveLoopLaws.lean and Coq/AdaptiveLoopLaws.v.
-- Checked with --safe.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module AdaptiveLoopLaws where

open import Data.Integer as ℤ using (+_; +<+)
open import Data.Nat using (ℕ; zero; suc; z≤n; s≤s)
open import Data.Product using (_×_; _,_)
open import Data.Rational as ℚ using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_; _<_; *<*; nonNegative)
open import Data.Rational.Properties as ℚP
  using (≤-refl; ≤-trans; <⇒≤; +-monoˡ-≤; *-monoˡ-≤-nonNeg; *-monoʳ-≤-nonNeg;
         *-zeroʳ; *-identityˡ)
open import Data.Rational.Solver using (module +-*-Solver)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)

open import UnfoldOpenSystemCategory using (OpenStep; StepAdmissible; v0; v1; supply)

open +-*-Solver

private
  0<1 : 0ℚ < 1ℚ
  0<1 = *<* (+<+ (s≤s z≤n))

  mul-nonneg : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  mul-nonneg {a} {b} ha hb =
    subst (_≤ a * b) (*-zeroʳ a) (*-monoˡ-≤-nonNeg a ⦃ nonNegative ha ⦄ hb)

qPow : ℚ → ℕ → ℚ
qPow _ zero = 1ℚ
qPow x (suc k) = x * qPow x k

private
  qPow-bounds : ∀ rho n → 0ℚ ≤ rho → rho ≤ 1ℚ → (0ℚ ≤ qPow rho n) × (qPow rho n ≤ 1ℚ)
  qPow-bounds _ zero _ _ = (<⇒≤ 0<1 , ≤-refl)
  qPow-bounds rho (suc k) h0 h1 =
    let (hk0 , hk1) = qPow-bounds rho k h0 h1
        hProd = ≤-trans (*-monoʳ-≤-nonNeg (qPow rho k) ⦃ nonNegative hk0 ⦄ h1)
                        (subst (λ u → u ≤ 1ℚ) (solve 1 (λ x → x := con 1ℚ :* x) refl (qPow rho k)) hk1)
    in (mul-nonneg h0 hk0 , hProd)

adaptive-loop-second-law :
  ∀ st → StepAdmissible st → supply st ≤ 0ℚ → v1 st ≤ v0 st
adaptive-loop-second-law st hAdm hClosed =
  let hDiff : v1 st - v0 st ≤ 0ℚ
      hDiff = ≤-trans hAdm hClosed
      hAdd = +-monoˡ-≤ (v0 st) hDiff
      hL : (v1 st - v0 st) + v0 st ≡ v1 st
      hL = solve 2 (λ a b → (b :- a) :+ a := b) refl (v0 st) (v1 st)
      hR : 0ℚ + v0 st ≡ v0 st
      hR = solve 1 (λ a → con 0ℚ :+ a := a) refl (v0 st)
  in subst (λ u → u ≤ v0 st) hL (subst (λ v → (v1 st - v0 st) + v0 st ≤ v) hR hAdd)

adaptive-gain-bounded :
  ∀ rho e0 e1 → 0ℚ ≤ rho → rho ≤ 1ℚ → 0ℚ ≤ e0 → e1 ≤ rho * e0 → e1 ≤ e0
adaptive-gain-bounded rho e0 e1 _ hRho1 he0 hBound =
  ≤-trans hBound
    (subst (rho * e0 ≤_) (*-identityˡ e0) (*-monoʳ-≤-nonNeg e0 ⦃ nonNegative he0 ⦄ hRho1))

adaptive-contraction-n-steps :
  ∀ rho e0 n → 0ℚ ≤ rho → rho ≤ 1ℚ → 0ℚ ≤ e0 →
  (0ℚ ≤ qPow rho n * e0) × (qPow rho n * e0 ≤ e0)
adaptive-contraction-n-steps rho e0 n hRho0 hRho1 he0 =
  let (hp0 , hp1) = qPow-bounds rho n hRho0 hRho1
  in ( mul-nonneg hp0 he0
     , subst (qPow rho n * e0 ≤_) (*-identityˡ e0) (*-monoʳ-≤-nonNeg e0 ⦃ nonNegative he0 ⦄ hp1) )
