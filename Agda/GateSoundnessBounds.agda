-- SPDX-FileCopyrightText: 2026 Santhosh Shyamsundar and Santosh Prabhu Shenbagamoorthy
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- UMST-Formal: GateSoundnessBounds.agda
--
-- Twin of Lean/UMST/GateSoundnessBounds.lean and Coq/GateSoundnessBounds.v: the three bounds the gate-soundness
-- monitor of umst-adk reads, over exact rationals.
--   (1) every recurrence rate at or above the upper enclosure u of 1 - α^(1/n) is rejected at level α:
--       (1 - u)^n ≤ α and u ≤ p ≤ 1 give (1 - p)^n ≤ α;
--   (2) two independent labels false with probabilities at most f₁ and f₂ are both false with probability at most
--       f₁ f₂ (independence stated as j ≡ a b);
--   (3) Ville's inequality over a finite horizon for the monitor's supermartingale (factor g₁ at a recurrence of
--       probability p, g₀ otherwise, p g₁ + (1 - p) g₀ ≤ 1): c · cross ≤ m, and at m = 1, c α = 1 the crossing
--       probability is at most α; the likelihood-ratio factors averaging to one at the tolerance ε with g₀ ≤ g₁
--       satisfy the hypothesis at every p ≤ ε.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module GateSoundnessBounds where

open import Data.Nat using (ℕ; zero; suc)
open import Data.Rational
  using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _-_; -_; _≤_; nonNegative)
open import Data.Rational.Properties
  using ( ≤-refl; ≤-reflexive; ≤-trans; _≤?_; +-mono-≤; +-monoʳ-≤; neg-antimono-≤; +-inverseʳ
        ; *-monoˡ-≤-nonNeg; *-zeroʳ; *-identityʳ; *-identityˡ; *-comm; nonNegative⁻¹ )
open import Data.Rational.Solver using (module +-*-Solver)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; subst)
  renaming (trans to ≡-trans)
open import Relation.Nullary using (yes; no)
open import LearningLoopLaws using (pow)

open +-*-Solver

private
  sub-nonneg : ∀ {p q} → p ≤ q → 0ℚ ≤ q - p
  sub-nonneg {p} {q} h = ≤-trans (≤-reflexive (sym (+-inverseʳ q))) (+-monoʳ-≤ q (neg-antimono-≤ h))

  mul-nonneg : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  mul-nonneg {a} ha hb = ≤-trans (≤-reflexive (sym (*-zeroʳ a))) (*-monoˡ-≤-nonNeg a {{nonNegative ha}} hb)

  mul-le-left : ∀ {r p q} → 0ℚ ≤ r → p ≤ q → r * p ≤ r * q
  mul-le-left {r} hr h = *-monoˡ-≤-nonNeg r {{nonNegative hr}} h

  mul-le-right : ∀ {r p q} → 0ℚ ≤ r → p ≤ q → p * r ≤ q * r
  mul-le-right {r} {p} {q} hr h =
    ≤-trans (≤-reflexive (*-comm p r)) (≤-trans (mul-le-left hr h) (≤-reflexive (*-comm r q)))

  0≤1 : 0ℚ ≤ 1ℚ
  0≤1 = nonNegative⁻¹ 1ℚ

  pow-nonneg : ∀ {x} → 0ℚ ≤ x → ∀ n → 0ℚ ≤ pow x n
  pow-nonneg hx zero    = 0≤1
  pow-nonneg hx (suc n) = mul-nonneg hx (pow-nonneg hx n)

  pow-mono : ∀ {a b} → 0ℚ ≤ a → a ≤ b → ∀ n → pow a n ≤ pow b n
  pow-mono ha hab zero    = ≤-refl
  pow-mono {a} {b} ha hab (suc n) =
    ≤-trans (mul-le-left ha (pow-mono ha hab n)) (mul-le-right (pow-nonneg (≤-trans ha hab) n) hab)

------------------------------------------------------------------------
-- 1. The zero-recurrence bound

zero-recurrence-bound : ∀ (n : ℕ) (α u p : ℚ) → u ≤ p → p ≤ 1ℚ → pow (1ℚ - u) n ≤ α → pow (1ℚ - p) n ≤ α
zero-recurrence-bound n α u p hup hp hu =
  ≤-trans (pow-mono (sub-nonneg hp) (+-monoʳ-≤ 1ℚ (neg-antimono-≤ hup)) n) hu

------------------------------------------------------------------------
-- 2. The concordance bound

concordance-bound : ∀ (a b f₁ f₂ j : ℚ) → 0ℚ ≤ a → a ≤ f₁ → 0ℚ ≤ b → b ≤ f₂ → j ≡ a * b → j ≤ f₁ * f₂
concordance-bound a b f₁ f₂ j ha haf hb hbf hj =
  ≤-trans (≤-reflexive hj) (≤-trans (mul-le-left ha hbf) (mul-le-right (≤-trans hb hbf) haf))

------------------------------------------------------------------------
-- 3. Ville's inequality over a finite horizon

-- The probability that the e-process started at m reaches c within T closes.
cross : ℚ → ℚ → ℚ → ℚ → ℕ → ℚ → ℚ
cross c p g₀ g₁ zero m with c ≤? m
... | yes _ = 1ℚ
... | no _  = 0ℚ
cross c p g₀ g₁ (suc T) m with c ≤? m
... | yes _ = 1ℚ
... | no _  = p * cross c p g₀ g₁ T (m * g₁) + (1ℚ - p) * cross c p g₀ g₁ T (m * g₀)

ville-finite-horizon : ∀ (c p g₀ g₁ : ℚ) → 0ℚ ≤ p → p ≤ 1ℚ → 0ℚ ≤ g₀ → 0ℚ ≤ g₁ →
  p * g₁ + (1ℚ - p) * g₀ ≤ 1ℚ → ∀ (T : ℕ) (m : ℚ) → 0ℚ ≤ m → c * cross c p g₀ g₁ T m ≤ m
ville-finite-horizon c p g₀ g₁ hp0 hp1 hg₀ hg₁ hs zero m hm with c ≤? m
... | yes h = ≤-trans (≤-reflexive (*-identityʳ c)) h
... | no _  = ≤-trans (≤-reflexive (*-zeroʳ c)) hm
ville-finite-horizon c p g₀ g₁ hp0 hp1 hg₀ hg₁ hs (suc T) m hm with c ≤? m
... | yes h = ≤-trans (≤-reflexive (*-identityʳ c)) h
... | no _  =
  ≤-trans (≤-reflexive (solve 5 (λ c p q x y → c :* (p :* x :+ q :* y) := p :* (c :* x) :+ q :* (c :* y))
                              refl c p (1ℚ - p) X Y))
    (≤-trans (+-mono-≤ (mul-le-left hp0 h₁) (mul-le-left (sub-nonneg hp1) h₀))
      (≤-trans (≤-reflexive (solve 5 (λ p q m a b → p :* (m :* a) :+ q :* (m :* b) := m :* (p :* a :+ q :* b))
                                   refl p (1ℚ - p) m g₁ g₀))
        (≤-trans (mul-le-left hm hs) (≤-reflexive (*-identityʳ m)))))
  where
  X = cross c p g₀ g₁ T (m * g₁)
  Y = cross c p g₀ g₁ T (m * g₀)
  h₁ = ville-finite-horizon c p g₀ g₁ hp0 hp1 hg₀ hg₁ hs T (m * g₁) (mul-nonneg hm hg₁)
  h₀ = ville-finite-horizon c p g₀ g₁ hp0 hp1 hg₀ hg₁ hs T (m * g₀) (mul-nonneg hm hg₀)

ville-level : ∀ (α c p g₀ g₁ : ℚ) (T : ℕ) → 0ℚ ≤ α → c * α ≡ 1ℚ → 0ℚ ≤ p → p ≤ 1ℚ → 0ℚ ≤ g₀ → 0ℚ ≤ g₁ →
  p * g₁ + (1ℚ - p) * g₀ ≤ 1ℚ → cross c p g₀ g₁ T 1ℚ ≤ α
ville-level α c p g₀ g₁ T hα hc hp0 hp1 hg₀ hg₁ hs =
  ≤-trans (≤-reflexive (≡-trans (sym (*-identityˡ Q)) (≡-trans (cong (_* Q) (sym hc))
            (solve 3 (λ c a q → (c :* a) :* q := a :* (c :* q)) refl c α Q))))
    (≤-trans (mul-le-left hα (ville-finite-horizon c p g₀ g₁ hp0 hp1 hg₀ hg₁ hs T 1ℚ 0≤1))
      (≤-reflexive (*-identityʳ α)))
  where
  Q = cross c p g₀ g₁ T 1ℚ

likelihood-ratio-supermartingale : ∀ (ε p g₀ g₁ : ℚ) → p ≤ ε → g₀ ≤ g₁ → ε * g₁ + (1ℚ - ε) * g₀ ≡ 1ℚ →
  p * g₁ + (1ℚ - p) * g₀ ≤ 1ℚ
likelihood-ratio-supermartingale ε p g₀ g₁ hpε hg havg =
  ≤-trans (≤-reflexive (solve 3 (λ p a b → p :* a :+ (con 1ℚ :- p) :* b := b :+ p :* (a :- b)) refl p g₁ g₀))
    (≤-trans (+-monoʳ-≤ g₀ (mul-le-right (sub-nonneg hg) hpε))
      (≤-reflexive (≡-trans (solve 3 (λ e a b → b :+ e :* (a :- b) := e :* a :+ (con 1ℚ :- e) :* b) refl ε g₁ g₀)
                            havg)))
