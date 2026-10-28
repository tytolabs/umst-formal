-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- Twin of Lean/PrimeSpectralCategory.lean: the guidance endofunctor acts on guided states by filtering the auxiliary
-- channel and leaves the thermodynamic state unchanged; it preserves identity and composition, the gate projection is
-- natural for it, and the gate check, its soundness and the admissibility it yields are invariant under it. Over
-- Agda/PrimeSpectralGuidance.agda and the decided gate of Agda/Concrete/Gate.agda; no postulate.

module PrimeSpectralCategory where

open import Data.Bool using (Bool; true)
open import Function using (_∘_; id)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)
open import Relation.Nullary using (does; yes; no)

open import Gate
open import PrimeSpectralGuidance

-- The endofunctor's action: filter the auxiliary channel, keep the thermodynamic state.
GuidanceF-map : ∀ {n} → (MultiplicativeChannel n → MultiplicativeChannel n) → GuidedState n → GuidedState n
GuidanceF-map f g = applyChannelFilter g f

-- The gate projection: the auxiliary channel is invisible to the thermodynamic gate.
gateProjection : ∀ {n} → GuidedState n → ThermodynamicState
gateProjection g = GuidedState.thermo g

-- The gate check as a Boolean: the decision of the gate.
gateCheck : ThermodynamicState → ThermodynamicState → Bool
gateCheck old new = does (gate old new)

-- A true gate check is admissibility.
gateCheckSound : ∀ old new → gateCheck old new ≡ true → Admissible old new
gateCheckSound old new h with gate old new | h
... | yes p | _ = p
... | no _  | ()

GuidanceF-id-map : ∀ {n} (g : GuidedState n) → GuidanceF-map id g ≡ g
GuidanceF-id-map (mkGuided t c) = refl

GuidanceF-map-comp : ∀ {n} (f g : MultiplicativeChannel n → MultiplicativeChannel n) (s : GuidedState n) →
  GuidanceF-map (f ∘ g) s ≡ GuidanceF-map f (GuidanceF-map g s)
GuidanceF-map-comp f g (mkGuided t c) = refl

gate-projection-naturality : ∀ {n} (f : MultiplicativeChannel n → MultiplicativeChannel n) (g : GuidedState n) →
  gateProjection (GuidanceF-map f g) ≡ gateProjection g
gate-projection-naturality f (mkGuided t c) = refl

gateCheck-guidance-naturality : ∀ {n} (f : MultiplicativeChannel n → MultiplicativeChannel n) (g t : GuidedState n) →
  gateCheck (GuidedState.thermo (GuidanceF-map f g)) (GuidedState.thermo (GuidanceF-map f t)) ≡
    gateCheck (GuidedState.thermo g) (GuidedState.thermo t)
gateCheck-guidance-naturality f (mkGuided t₁ c₁) (mkGuided t₂ c₂) = refl

gateCheckSound-guidance : ∀ {n} (f : MultiplicativeChannel n → MultiplicativeChannel n) (g t : GuidedState n) →
  gateCheck (GuidedState.thermo g) (GuidedState.thermo t) ≡ true →
  gateCheck (GuidedState.thermo (GuidanceF-map f g)) (GuidedState.thermo (GuidanceF-map f t)) ≡ true
gateCheckSound-guidance f g t h = trans (gateCheck-guidance-naturality f g t) h

admissible-of-gateCheck-guidance : ∀ {n} (f : MultiplicativeChannel n → MultiplicativeChannel n) (g t : GuidedState n) →
  gateCheck (GuidedState.thermo g) (GuidedState.thermo t) ≡ true →
  Admissible (GuidedState.thermo (GuidanceF-map f g)) (GuidedState.thermo (GuidanceF-map f t))
admissible-of-gateCheck-guidance f g t h = gateCheckSound _ _ (gateCheckSound-guidance f g t h)
