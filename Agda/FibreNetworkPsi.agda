-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- FibreNetworkPsi (FORMAL-FIBRE-NETWORK-PSI-CONVEX) — van Wyk (1946)
-- fibre-network compression free energy convexity & typed domain
-- refusal. Twin of Lean/FibreNetworkPsi.lean & Coq/FibreNetworkPsi.v.
-- Checked with --safe.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module FibreNetworkPsi where

open import Data.Integer as ℤ using (+_; +<+)
open import Data.Nat using (z≤n; s≤s)
open import Data.Rational as ℚ
  using (ℚ; 0ℚ; 1ℚ; _+_; _-_; -_; _*_; _≤_; _<_; _<?_; *<*; nonNegative)
open import Data.Rational.Properties as ℚP
  using (≤-total; <⇒≤; <-irrefl; ≤-<-trans;
         +-mono-≤; +-mono-<; +-monoˡ-≤; +-monoʳ-≤; +-identityʳ; +-inverseʳ;
         *-monoˡ-≤-nonNeg; *-zeroʳ)
open import Data.Rational.Solver using (module +-*-Solver)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Relation.Nullary using (yes; no)

open +-*-Solver

private
  0<1 : 0ℚ < 1ℚ
  0<1 = *<* (+<+ (s≤s z≤n))

  two : ℚ
  two = 1ℚ + 1ℚ

  three : ℚ
  three = two + 1ℚ

  0<two : 0ℚ < two
  0<two = +-mono-< 0<1 0<1

  mul-nonneg : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  mul-nonneg {a} {b} ha hb =
    subst (_≤ a * b) (*-zeroʳ a) (*-monoˡ-≤-nonNeg a ⦃ nonNegative ha ⦄ hb)

  sub-nonneg : ∀ {p q} → p ≤ q → 0ℚ ≤ q - p
  sub-nonneg {p} {q} hpq = subst (_≤ q - p) (+-inverseʳ p) (+-monoˡ-≤ (- p) hpq)

  sq-nonneg : ∀ x → 0ℚ ≤ x * x
  sq-nonneg x with ≤-total x 0ℚ
  ... | inj₁ hx0 =
        let hnx : 0ℚ ≤ - x
            hnx = subst (0ℚ ≤_) (solve 1 (λ v → con 0ℚ :- v := :- v) refl x) (sub-nonneg hx0)
        in subst (0ℚ ≤_) (solve 1 (λ v → (:- v) :* (:- v) := v :* v) refl x) (mul-nonneg hnx hnx)
  ... | inj₂ h0x = mul-nonneg h0x h0x

data FibreEval : Set where
  admitted : ℚ → FibreEval
  refused  : FibreEval

vanWykPsi : ℚ → ℚ → ℚ → ℚ
vanWykPsi c nu0 nu = c * (nu - nu0) * (nu - nu0) * (nu - nu0)

vanWykDpsi : ℚ → ℚ → ℚ → ℚ
vanWykDpsi c nu0 nu = three * c * (nu - nu0) * (nu - nu0)

evalVanWyk : ℚ → ℚ → ℚ → FibreEval
evalVanWyk c nu0 nu with nu <? nu0
... | yes _ = refused
... | no _  with c <? 0ℚ
...   | yes _ = refused
...   | no _  = admitted (vanWykPsi c nu0 nu)

van-wyk-psi-nonneg :
  ∀ c nu0 nu → 0ℚ ≤ c → nu0 ≤ nu → 0ℚ ≤ vanWykPsi c nu0 nu
van-wyk-psi-nonneg c nu0 nu hC hDom =
  let d = sub-nonneg hDom in
  mul-nonneg (mul-nonneg (mul-nonneg hC d) d) d

van-wyk-psi-convex :
  ∀ c nu0 nu1 nu2 → 0ℚ ≤ c → nu0 ≤ nu1 → nu0 ≤ nu2 →
  vanWykPsi c nu0 nu1 + vanWykDpsi c nu0 nu1 * (nu2 - nu1) ≤ vanWykPsi c nu0 nu2
van-wyk-psi-convex c nu0 nu1 nu2 hC h1 h2 =
  let lhs = vanWykPsi c nu0 nu1 + vanWykDpsi c nu0 nu1 * (nu2 - nu1)
      gap = c * ((nu2 - nu1) * (nu2 - nu1)) * ((nu2 - nu0) + two * (nu1 - nu0))
      hLin : 0ℚ ≤ (nu2 - nu0) + two * (nu1 - nu0)
      hLin = subst (λ u → u ≤ (nu2 - nu0) + two * (nu1 - nu0)) (+-identityʳ 0ℚ)
                   (+-mono-≤ (sub-nonneg h2) (mul-nonneg (<⇒≤ 0<two) (sub-nonneg h1)))
      hGap≥ : 0ℚ ≤ gap
      hGap≥ = mul-nonneg (mul-nonneg hC (sq-nonneg (nu2 - nu1))) hLin
      hEq : vanWykPsi c nu0 nu2 ≡ lhs + gap
      hEq = solve 4 (λ vc vn0 vn1 vn2 →
        vc :* (vn2 :- vn0) :* (vn2 :- vn0) :* (vn2 :- vn0)
        := (vc :* (vn1 :- vn0) :* (vn1 :- vn0) :* (vn1 :- vn0)
            :+ con three :* vc :* (vn1 :- vn0) :* (vn1 :- vn0) :* (vn2 :- vn1))
           :+ vc :* ((vn2 :- vn1) :* (vn2 :- vn1)) :* ((vn2 :- vn0) :+ con two :* (vn1 :- vn0)))
        refl c nu0 nu1 nu2
  in subst (lhs ≤_) (sym hEq)
           (subst (λ u → u ≤ lhs + gap) (+-identityʳ lhs) (+-monoʳ-≤ lhs hGap≥))

van-wyk-outside-domain-refused :
  ∀ c nu0 nu → nu < nu0 → evalVanWyk c nu0 nu ≡ refused
van-wyk-outside-domain-refused c nu0 nu hOut with nu <? nu0
... | yes _ = refl
... | no ¬lt = ⊥-elim (¬lt hOut)
      where open import Data.Empty using (⊥-elim)
