-- SPDX-FileCopyrightText: 2026 Santhosh Shyamsundar and Santosh Prabhu Shenbagamoorthy
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- UMST-Formal: ConditionalInformation.agda
--
-- Twin of Lean/ConditionalInformation.lean and Coq/ConditionalInformation.v, over rationals (the standard library
-- has no real logarithm). The summed Gibbs step: terms t with j - r <= t over a joint whose masses j and products
-- r = p(x)q(y) both sum to one have a non-negative sum (gibbs-sum-nonneg), the sum that is I(X; Y). Over the
-- entropies of a history (Y1, Y2): the chain rule (chain-rule), I(X; Y2 | Y1) >= 0 from the data-processing order
-- I(X; Y1) <= I(X; Y1, Y2) (conditional-nonneg), and zero for a readout of Y1, which carries the order both ways
-- (readout-conditional-zero); H(Y) <= H(X, Y) gives I(X; Y) <= H(X) (mi-le-entropy). A cyclic turn whose prediction
-- carries no information admits no work (turn-product-cyclic-work-nonpos), the measurement-energy bound of zero
-- information being zero (zero-info-zero-energy).
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module ConditionalInformation where

open import Data.List using (List; []; _∷_; foldr)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Rational using (ℚ; 0ℚ; _+_; _*_; _-_; -_; _≤_)
open import Data.Rational.Properties
  using (≤-refl; ≤-reflexive; ≤-trans; ≤-antisym; +-mono-≤; +-monoˡ-≤; +-monoʳ-≤; *-zeroʳ; *-zeroˡ)
open import Data.Rational.Solver using (module +-*-Solver)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)

open import Process
open import PredictionFeedback
open +-*-Solver

-- One term of the Gibbs sum: the joint mass j, the product of marginals r, and the term t = j ln(j / r).
record GibbsTerm : Set where
  constructor term
  field
    mass prod value : ℚ
open GibbsTerm

sumOf : (GibbsTerm → ℚ) → List GibbsTerm → ℚ
sumOf f = foldr (λ x acc → f x + acc) 0ℚ

gap : GibbsTerm → ℚ
gap x = mass x - prod x

sum-gap : ∀ xs → sumOf gap xs ≡ sumOf mass xs - sumOf prod xs
sum-gap [] = solve 0 (con 0ℚ := con 0ℚ :- con 0ℚ) refl
sum-gap (x ∷ xs) = trans (cong (gap x +_) (sum-gap xs))
  (solve 4 (λ j r sj sr → (j :- r) :+ (sj :- sr) := (j :+ sj) :- (r :+ sr)) refl (mass x) (prod x) (sumOf mass xs) (sumOf prod xs))

sum-mono : ∀ (f g : GibbsTerm → ℚ) xs → All (λ x → f x ≤ g x) xs → sumOf f xs ≤ sumOf g xs
sum-mono f g [] [] = ≤-refl
sum-mono f g (x ∷ xs) (h ∷ hs) = +-mono-≤ h (sum-mono f g xs hs)

-- The summed Gibbs step: j - r <= t term by term and equal sums of j and r give a non-negative sum of t.
gibbs-sum-nonneg : ∀ xs → All (λ x → gap x ≤ value x) xs → sumOf mass xs ≡ sumOf prod xs → 0ℚ ≤ sumOf value xs
gibbs-sum-nonneg xs h e = ≤-trans (≤-reflexive zero≡) (sum-mono gap value xs h)
  where
    zero≡ : 0ℚ ≡ sumOf gap xs
    zero≡ = sym (trans (sum-gap xs) (trans (cong (_- sumOf prod xs) e) (solve 1 (λ s → s :- s := con 0ℚ) refl (sumOf prod xs))))

-- I(X; Y) = H(X) + H(Y) - H(X, Y) and I(X; Y2 | Y1) = H(X, Y1) + H(Y1, Y2) - H(Y1) - H(X, Y1, Y2).
mi : ℚ → ℚ → ℚ → ℚ
mi hX hY hXY = hX + hY - hXY

cmi : ℚ → ℚ → ℚ → ℚ → ℚ
cmi hXY₁ hY hY₁ hXY = hXY₁ + hY - hY₁ - hXY

-- The chain rule: I(X; Y1, Y2) = I(X; Y1) + I(X; Y2 | Y1).
chain-rule : ∀ hX hY₁ hXY₁ hY hXY → mi hX hY hXY ≡ mi hX hY₁ hXY₁ + cmi hXY₁ hY hY₁ hXY
chain-rule hX hY₁ hXY₁ hY hXY =
  solve 5 (λ x y₁ xy₁ y xy → x :+ y :- xy := (x :+ y₁ :- xy₁) :+ (xy₁ :+ y :- y₁ :- xy)) refl hX hY₁ hXY₁ hY hXY

-- a <= a + c gives 0 <= c.
shift : ∀ a c → a ≤ a + c → 0ℚ ≤ c
shift a c h = subst₂ _≤_ (solve 1 (λ a → (:- a) :+ a := con 0ℚ) refl a) (solve 2 (λ a c → (:- a) :+ (a :+ c) := c) refl a c)
  (+-monoʳ-≤ (- a) h)

-- I(X; Y2 | Y1) >= 0 from the data-processing order I(X; Y1) <= I(X; Y1, Y2).
conditional-nonneg : ∀ hX hY₁ hXY₁ hY hXY → mi hX hY₁ hXY₁ ≤ mi hX hY hXY → 0ℚ ≤ cmi hXY₁ hY hY₁ hXY
conditional-nonneg hX hY₁ hXY₁ hY hXY h =
  shift (mi hX hY₁ hXY₁) (cmi hXY₁ hY hY₁ hXY) (subst (mi hX hY₁ hXY₁ ≤_) (chain-rule hX hY₁ hXY₁ hY hXY) h)

-- A readout of the earlier record carries the order both ways, and I(X; Y2 | Y1) = 0.
readout-conditional-zero : ∀ hX hY₁ hXY₁ hY hXY →
  mi hX hY₁ hXY₁ ≤ mi hX hY hXY → mi hX hY hXY ≤ mi hX hY₁ hXY₁ → cmi hXY₁ hY hY₁ hXY ≡ 0ℚ
readout-conditional-zero hX hY₁ hXY₁ hY hXY h₁ h₂ =
  trans (solve 2 (λ a c → c := (:- a) :+ (a :+ c)) refl i₁ c)
    (trans (cong ((- i₁) +_) (trans (sym (chain-rule hX hY₁ hXY₁ hY hXY)) (≤-antisym h₂ h₁)))
      (solve 1 (λ a → (:- a) :+ a := con 0ℚ) refl i₁))
  where
    i₁ = mi hX hY₁ hXY₁
    c = cmi hXY₁ hY hY₁ hXY

-- H(Y) <= H(X, Y) gives I(X; Y) <= H(X).
mi-le-entropy : ∀ hX hY hXY → hY ≤ hXY → mi hX hY hXY ≤ hX
mi-le-entropy hX hY hXY h = ≤-trans (+-monoˡ-≤ (- hXY) (+-monoʳ-≤ hX h))
  (≤-reflexive (solve 2 (λ x xy → x :+ xy :- xy := x) refl hX hXY))

-- The measurement-energy bound I * k_B T, zero at zero information.
measurementEnergy : ℚ → ℚ → ℚ
measurementEnergy kBT i = i * kBT

zero-info-zero-energy : ∀ kBT → measurementEnergy kBT 0ℚ ≡ 0ℚ
zero-info-zero-energy kBT = *-zeroˡ kBT

-- A cyclic admissible turn whose prediction carries no information extracts at most 0.
turn-product-cyclic-work-nonpos : ∀ t → Turn.info t ≡ 0ℚ → TurnAdmissible t → Turn.deltaF t ≡ 0ℚ → Turn.extWork t ≤ 0ℚ
turn-product-cyclic-work-nonpos t hi h hF =
  ≤-trans (turn-cyclic-work-le t h hF) (≤-reflexive (trans (cong (Turn.kBT t *_) hi) (*-zeroʳ (Turn.kBT t))))
