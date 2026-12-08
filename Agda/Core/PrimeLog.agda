-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- UMST-Formal: Core/PrimeLog.agda
--
-- Twin of Lean/Core/PrimeLog.lean and Coq/Core/PrimeLog.v over exact
-- rationals: canonical prime-exponent invariance across unreduced
-- integer encodings, additive prime-log homomorphism, full signed
-- per-prime log enclosure, and decision soundness.
-- Checked under --safe with zero postulates.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Core.PrimeLog where

open import Data.List using (List; []; _∷_; _++_)
open import Data.Nat using (ℕ) renaming (_*_ to _*ₙ_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; _+_; _*_; _-_; -_; _≤_; _<_; nonNegative; nonPositive)
open import Data.Rational.Properties
  using (≤-trans; <-≤-trans; ≤-<-trans; ≤-total; *-monoˡ-≤-nonNeg; *-monoˡ-≤-nonPos)
open import Data.Rational.Solver using (module +-*-Solver)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

open +-*-Solver

-- Canonical prime-exponent invariance across unreduced integer encodings (a, b) and (c, d)
-- with a * d = c * b for any additive p-adic valuation v(x * y) = v(x) + v(y).
prime-exponent-canonical : ∀ (v : ℕ → ℚ) a b c d →
  (∀ x y → v (x *ₙ y) ≡ v x + v y) →
  a *ₙ d ≡ c *ₙ b →
  v a - v b ≡ v c - v d
prime-exponent-canonical v a b c d hmul heq =
  let hsum : v a + v d ≡ v c + v b
      hsum = trans (sym (hmul a d)) (trans (cong v heq) (hmul c b))
  in trans
       (solve 3 (λ va vb vd → va :- vb := (va :+ vd) :- vb :- vd) refl (v a) (v b) (v d))
       (trans
         (cong (λ z → z - v b - v d) hsum)
         (solve 3 (λ vc vb vd → (vc :+ vb) :- vb :- vd := vc :- vd) refl (v c) (v b) (v d)))

-- Exact linear combination of prime logs over a finite list of (exponent, log_p) pairs.
logLinearSum : List (ℚ × ℚ) → ℚ
logLinearSum [] = 0ℚ
logLinearSum ((e , lp) ∷ rest) = e * lp + logLinearSum rest

-- Additive homomorphism: multiplying two prime-exponent vectors (concatenation) adds their log sums.
log-rat-eq-sum : ∀ xs ys →
  logLinearSum (xs ++ ys) ≡ logLinearSum xs + logLinearSum ys
log-rat-eq-sum [] ys =
  solve 1 (λ y → y := con 0ℚ :+ y) refl (logLinearSum ys)
log-rat-eq-sum ((e , lp) ∷ xs) ys =
  trans
    (cong (e * lp +_) (log-rat-eq-sum xs ys))
    (solve 3 (λ a b c → a :+ (b :+ c) := (a :+ b) :+ c) refl (e * lp) (logLinearSum xs) (logLinearSum ys))

-- Full signed per-prime enclosure: covers both e >= 0 and e <= 0 via ≤-total.
log-rat-enclosure : ∀ e lo hi x →
  lo ≤ x → x ≤ hi →
  ((0ℚ ≤ e) × (e * hi - e * lo ≡ e * (hi - lo)) × (e * lo ≤ e * x) × (e * x ≤ e * hi))
  ⊎
  ((e ≤ 0ℚ) × (e * lo - e * hi ≡ (- e) * (hi - lo)) × (e * hi ≤ e * x) × (e * x ≤ e * lo))
log-rat-enclosure e lo hi x hlo hhi with ≤-total 0ℚ e
... | inj₁ he =
  inj₁ (he ,
    solve 3 (λ a b c → a :* c :- a :* b := a :* (c :- b)) refl e lo hi ,
    *-monoˡ-≤-nonNeg e {{nonNegative he}} hlo ,
    *-monoˡ-≤-nonNeg e {{nonNegative he}} hhi)
... | inj₂ he =
  inj₂ (he ,
    solve 3 (λ a b c → a :* b :- a :* c := (:- a) :* (c :- b)) refl e lo hi ,
    *-monoˡ-≤-nonPos e {{nonPositive he}} hhi ,
    *-monoˡ-≤-nonPos e {{nonPositive he}} hlo)

decision-sound : ∀ lo hi val rhs lhs →
  lo ≤ val → val ≤ hi →
  (hi ≤ rhs → val ≤ rhs) ×
  (lhs ≤ lo → lhs ≤ val) ×
  (hi < rhs → val < rhs) ×
  (lhs < lo → lhs < val)
decision-sound lo hi val rhs lhs hlo hhi =
  (λ h → ≤-trans hhi h) ,
  (λ h → ≤-trans h hlo) ,
  (λ h → ≤-<-trans hhi h) ,
  (λ h → <-≤-trans h hlo)
