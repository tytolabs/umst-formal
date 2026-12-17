-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# OPTIONS --safe #-}

module QuadraticDrag where

open import Data.Rational using (ℚ; _+_; _-_; _*_; -_; _≤_; _<_; 0ℚ)
open import Data.Rational.Base using (nonNegative; positive)
import Data.Rational.Properties as ℚP
open import Data.Rational.Solver using (module +-*-Solver)
open import Relation.Binary.PropositionalEquality using (refl; subst)

open +-*-Solver

dragPower : ℚ → ℚ → ℚ
dragPower cD v = cD * v * v * v

private
  mul-nonneg : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  mul-nonneg {a} {b} ha hb =
    subst (λ u → u ≤ a * b) (ℚP.*-zeroʳ a) (ℚP.*-monoˡ-≤-nonNeg a ⦃ nonNegative ha ⦄ hb)

  mul-pos : ∀ {a b} → 0ℚ < a → 0ℚ < b → 0ℚ < a * b
  mul-pos {a} {b} ha hb =
    subst (λ u → u < a * b) (ℚP.*-zeroˡ b) (ℚP.*-monoˡ-<-pos b ⦃ positive hb ⦄ ha)

quadratic-drag-power-nonneg : ∀ cD v → 0ℚ ≤ cD → 0ℚ ≤ v → 0ℚ ≤ dragPower cD v
quadratic-drag-power-nonneg _ _ hC hv =
  mul-nonneg (mul-nonneg (mul-nonneg hC hv) hv) hv

flight-energy-nonincreasing :
  ∀ e0 dt cD v → 0ℚ ≤ dt → 0ℚ ≤ cD → 0ℚ ≤ v →
  e0 - dt * dragPower cD v ≤ e0
flight-energy-nonincreasing e0 dt cD v hDt hC hv =
  let hd = mul-nonneg hDt (quadratic-drag-power-nonneg cD v hC hv)
      hSub = ℚP.+-monoˡ-≤ (e0 - dt * dragPower cD v) hd
  in subst (λ u → u ≤ e0)
           (solve 2 (λ ve vd → con 0ℚ :+ (ve :- vd) := ve :- vd) refl e0 (dt * dragPower cD v))
           (subst (λ u → 0ℚ + (e0 - dt * dragPower cD v) ≤ u)
                  (solve 2 (λ ve vd → vd :+ (ve :- vd) := ve) refl e0 (dt * dragPower cD v))
                  hSub)

negative-drag-refused : ∀ cD v → cD < 0ℚ → 0ℚ < v → dragPower cD v < 0ℚ
negative-drag-refused cD v hC hv =
  let hNegC : 0ℚ < - cD
      hNegC = subst (λ u → 0ℚ < u) (ℚP.+-identityˡ (- cD))
                    (subst (λ u → u < 0ℚ + (- cD)) (ℚP.+-inverseʳ cD) (ℚP.+-monoˡ-< (- cD) hC))
      hv3 = mul-pos hv (mul-pos hv hv)
      hPos = mul-pos hNegC hv3
      hPos2 : 0ℚ < - (dragPower cD v)
      hPos2 = subst (λ u → 0ℚ < u)
                    (solve 2 (λ vc vv → (:- vc) :* (vv :* (vv :* vv)) := :- (((vc :* vv) :* vv) :* vv)) refl cD v)
                    hPos
      hLt = ℚP.+-monoˡ-< (dragPower cD v) hPos2
  in subst (λ u → u < 0ℚ)
           (solve 1 (λ vp → con 0ℚ :+ vp := vp) refl (dragPower cD v))
           (subst (λ u → 0ℚ + dragPower cD v < u)
                  (solve 1 (λ vp → (:- vp) :+ vp := con 0ℚ) refl (dragPower cD v))
                  hLt)
