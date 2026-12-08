-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: MIT
------------------------------------------------------------------------
-- UMST-Formal: PrimeSpectralGuidance.agda
-- Prime-statistics-inspired guidance on auxiliary multiplicative channels.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module PrimeSpectralGuidance where

open import Data.Fin using (Fin)
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Rational.Properties using (*-identityˡ; *-distribʳ-+; +-inverseʳ; neg-distribˡ-*)
open import Data.Rational as ℚ using (ℚ; 0ℚ; 1ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Gate

data AdmissibleN : ℕ → ThermodynamicState → ThermodynamicState → Set where
  admissibleN-zero : ∀ {s} → AdmissibleN zero s s
  admissibleN-step : ∀ {m s₁ s₂ s₃} →
    Admissible s₁ s₂ → AdmissibleN m s₂ s₃ → AdmissibleN (suc m) s₁ s₃

admissibleN-compose : ∀ {m k s₁ s₂ s₃} →
  AdmissibleN m s₁ s₂ → AdmissibleN k s₂ s₃ → AdmissibleN (m + k) s₁ s₃
admissibleN-compose admissibleN-zero h₂ = h₂
admissibleN-compose (admissibleN-step h₁₂ h₂) h₃ =
  admissibleN-step h₁₂ (admissibleN-compose h₂ h₃)

record MultiplicativeChannel (n : ℕ) : Set where
  constructor mkChannel
  field
    values : Fin n → ℚ

-- von Mangoldt surrogate: Lean-primary full definition; Agda carries gate-preservation proofs.
vonMangoldtWeight : ℕ → ℚ
vonMangoldtWeight _ = 0ℚ

spectralFilter : ∀ {T} → (Fin T → ℚ) → MultiplicativeChannel T → MultiplicativeChannel T
spectralFilter weights (mkChannel vals) = record { values = λ i → weights i ℚ.* vals i }

spectralFilter-values : ∀ {T} (w : Fin T → ℚ) (s : MultiplicativeChannel T) (i : Fin T) →
  MultiplicativeChannel.values (spectralFilter w s) i ≡ w i ℚ.* MultiplicativeChannel.values s i
spectralFilter-values _ (mkChannel _) _ = refl

spectralFilter-id-at : ∀ {T} (s : MultiplicativeChannel T) (i : Fin T) →
  MultiplicativeChannel.values (spectralFilter (λ _ → 1ℚ) s) i ≡ MultiplicativeChannel.values s i
spectralFilter-id-at (mkChannel vals) i = *-identityˡ (vals i)

spectralFilter-perturb : ∀ {T} (w : Fin T → ℚ) (s : MultiplicativeChannel T) (i : Fin T) →
  (MultiplicativeChannel.values (spectralFilter w s) i ℚ.- MultiplicativeChannel.values s i)
  ≡ ((w i ℚ.- 1ℚ) ℚ.* MultiplicativeChannel.values s i)
spectralFilter-perturb w (mkChannel vals) i =
  sym
    (trans
      (*-distribʳ-+ (vals i) (w i) (ℚ.- 1ℚ))
      (cong (λ x → (w i ℚ.* vals i) ℚ.+ x)
        (trans (sym (neg-distribˡ-* 1ℚ (vals i))) (cong ℚ.-_ (*-identityˡ (vals i))))))

spectralFilter-perturb-zero : ∀ {T} (s : MultiplicativeChannel T) (i : Fin T) →
  (MultiplicativeChannel.values (spectralFilter (λ _ → 1ℚ) s) i ℚ.- MultiplicativeChannel.values s i)
  ≡ 0ℚ
spectralFilter-perturb-zero (mkChannel vals) i =
  trans
    (cong (λ x → x ℚ.- vals i) (*-identityˡ (vals i)))
    (+-inverseʳ (vals i))

record GuidedState (n : ℕ) : Set where
  constructor mkGuided
  field
    thermo  : ThermodynamicState
    channel : MultiplicativeChannel n

applyChannelFilter : ∀ {n} → GuidedState n → (MultiplicativeChannel n → MultiplicativeChannel n) → GuidedState n
applyChannelFilter (mkGuided t c) f = record
  { thermo  = t
  ; channel = f c
  }

applyChannelFilter-admissible : ∀ {n} (g₁ g₂ : GuidedState n)
  (h : Admissible (GuidedState.thermo g₁) (GuidedState.thermo g₂))
  (f : MultiplicativeChannel n → MultiplicativeChannel n) →
  Admissible (GuidedState.thermo (applyChannelFilter g₁ f)) (GuidedState.thermo (applyChannelFilter g₂ f))
applyChannelFilter-admissible g₁ g₂ h f = h

guidance-preserves-admissible : ∀ {n} (old new : ThermodynamicState)
  (h : Admissible old new) (f : MultiplicativeChannel n → MultiplicativeChannel n) →
  Admissible old new
guidance-preserves-admissible old new h f = h

applyChannelFilter-admissibleN : ∀ {n} (m : ℕ) (g₁ g₂ : GuidedState n)
  (h : AdmissibleN m (GuidedState.thermo g₁) (GuidedState.thermo g₂))
  (f : MultiplicativeChannel n → MultiplicativeChannel n) →
  AdmissibleN m (GuidedState.thermo (applyChannelFilter g₁ f)) (GuidedState.thermo (applyChannelFilter g₂ f))
applyChannelFilter-admissibleN _ _ _ h _ = h

kleisli-guidance-commute : ∀ {n} (m k : ℕ) (g₁ g₂ g₃ : GuidedState n)
  (h₁ : AdmissibleN m (GuidedState.thermo g₁) (GuidedState.thermo g₂))
  (h₂ : AdmissibleN k (GuidedState.thermo g₂) (GuidedState.thermo g₃))
  (f : MultiplicativeChannel n → MultiplicativeChannel n) →
  AdmissibleN (m + k) (GuidedState.thermo (applyChannelFilter g₁ f)) (GuidedState.thermo (applyChannelFilter g₃ f))
kleisli-guidance-commute _ _ _ _ _ h₁ h₂ _ = admissibleN-compose h₁ h₂
