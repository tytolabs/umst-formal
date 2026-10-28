-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- UMST-Formal: Web/WebMat.agda
--
-- Twin of Lean/Web/WebMat.lean and Coq/Web/WebMat.v: the thin category WebMat of web states whose arrows witness
-- admissibility of their target, the proposal endofunctor and the gate natural transformation GateNT. Lean equates
-- two arrows by definitional proof irrelevance; here two witnesses of a rational inequality are equal by
-- Data.Rational.Properties.≤-irrelevant, so the category laws are the same equalities.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Web.WebMat where

open import Data.Bool using (true; false)
open import Data.Empty using (⊥-elim)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₂)
open import Data.Rational using (ℚ)
open import Data.Rational.Properties using (≤-irrelevant)
open import Function using (_⇔_; mk⇔; Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst)

open import Web

Obj : Set
Obj = WebStateTensor

record Hom (ε : ℚ) (prior next : Obj) : Set where
  constructor hom
  field
    gate-ok : is-admissible next ε

open Hom

hom-ext : ∀ {ε s t} (f g : Hom ε s t) → f ≡ g
hom-ext (hom p) (hom q) = cong hom (≤-irrelevant p q)

idHom : ∀ ε s → is-admissible s ε → Hom ε s s
idHom _ _ h = hom h

compHom : ∀ ε {s s' s''} → Hom ε s s' → Hom ε s' s'' → Hom ε s s''
compHom _ _ g = hom (gate-ok g)

hom-id-comp : ∀ ε {s t} (f : Hom ε s t) (hs : is-admissible s ε) → compHom ε (idHom ε s hs) f ≡ f
hom-id-comp _ f _ = hom-ext _ f

hom-comp-id : ∀ ε {s t} (f : Hom ε s t) (h : is-admissible t ε) → compHom ε f (idHom ε t h) ≡ f
hom-comp-id _ f _ = hom-ext _ f

hom-comp-assoc : ∀ ε {s s' s'' s'''} (f : Hom ε s s') (g : Hom ε s' s'') (h : Hom ε s'' s''') →
  compHom ε (compHom ε f g) h ≡ compHom ε f (compHom ε g h)
hom-comp-assoc _ _ _ _ = refl

proposal-preserves : ℚ → (Obj → Obj) → Set
proposal-preserves ε propose = ∀ s → is-admissible s ε → is-admissible (propose s) ε

mapObj : (Obj → Obj) → Obj → Obj
mapObj propose s = propose s

mapHom : ∀ propose {ε} → proposal-preserves ε propose → ∀ {s t} → Hom ε s t → Hom ε (propose s) (propose t)
mapHom propose h {t = t} f = hom (h t (gate-ok f))

proposal-map-id : ∀ ε propose (h : proposal-preserves ε propose) s (hs : is-admissible s ε) →
  mapHom propose h (idHom ε s hs) ≡ idHom ε (propose s) (h s hs)
proposal-map-id _ _ _ _ _ = refl

proposal-map-comp : ∀ ε propose (h : proposal-preserves ε propose) {s s' s''} (f : Hom ε s s') (g : Hom ε s' s'') →
  mapHom propose h (compHom ε f g) ≡ compHom ε (mapHom propose h f) (mapHom propose h g)
proposal-map-comp _ _ _ _ _ = refl

proposal-mapObj-comp : ∀ (propose g : Obj → Obj) s → mapObj (λ x → propose (g x)) s ≡ mapObj propose (mapObj g s)
proposal-mapObj-comp _ _ _ = refl

classify : ℚ → (Obj → Obj) → Obj → Maybe Obj
classify ε propose s = makeWebGateArrow ε propose s

gateNT : ℚ → (Obj → Obj) → Obj → Maybe Obj
gateNT ε propose s = classify ε propose s

gateNT-def : ∀ ε propose s → gateNT ε propose s ≡ gate-on (webGateCheck (propose s) ε) (propose s)
gateNT-def _ _ _ = refl

gateNT-eq-makeWebGateArrow : ∀ ε propose s → gateNT ε propose s ≡ makeWebGateArrow ε propose s
gateNT-eq-makeWebGateArrow _ _ _ = refl

gate-on-true : ∀ {b} x → b ≡ true → gate-on b x ≡ just x
gate-on-true _ refl = refl

gateNT-some-iff : ∀ ε propose s → (Σ Obj λ s' → gateNT ε propose s ≡ just s') ⇔ is-admissible (propose s) ε
gateNT-some-iff ε propose s = mk⇔
  (λ { (s' , e) → Equivalence.to (webGateCheck-true-iff (propose s) ε)
                    (Data.Product.proj₁ (gate-on-just (webGateCheck (propose s) ε) (propose s) s' e)) })
  (λ h → propose s , gate-on-true (propose s) (Equivalence.from (webGateCheck-true-iff (propose s) ε) h))

gateNT-well-typed : ∀ ε propose → web-well-typed ε (makeWebGateArrow ε propose)
gateNT-well-typed = makeWebGateArrow-well-typed

gateNT-natural-step : ∀ ε propose → proposal-preserves ε propose → ∀ {s t} → Hom ε s t →
  is-admissible (propose t) ε × (gateNT ε propose t ≡ just (propose t))
gateNT-natural-step ε propose h {t = t} f =
  ht , gate-on-true (propose t) (Equivalence.from (webGateCheck-true-iff (propose t) ε) ht)
  where ht = h t (gate-ok f)

gateNT-natural : ∀ ε propose → proposal-preserves ε propose → ∀ {s t} → Hom ε s t →
  gateNT ε propose t ≡ just (propose t)
gateNT-natural ε propose h f = proj₂ (gateNT-natural-step ε propose h f)

gateNT-on-mapObj : ∀ ε propose t → gateNT ε propose (mapObj propose t) ≡ makeWebGateArrow ε propose (propose t)
gateNT-on-mapObj _ _ _ = refl

neutral-idHom : Hom defaultIntTolerance neutral neutral
neutral-idHom = idHom defaultIntTolerance neutral neutral-admissible

gate-on-false : ∀ {b} x → (b ≡ true → Data.Empty.⊥) → gate-on b x ≡ nothing
gate-on-false {true}  _ n = ⊥-elim (n refl)
gate-on-false {false} _ _ = refl

gateNT-rejects-heavy : ∀ propose → propose neutral ≡ heavyPresentation →
  gateNT defaultIntTolerance propose neutral ≡ nothing
gateNT-rejects-heavy propose hh =
  gate-on-false (propose neutral)
    (λ e → heavy-inadmissible
      (subst (λ z → is-admissible z defaultIntTolerance) hh
        (Equivalence.to (webGateCheck-true-iff (propose neutral) defaultIntTolerance) e)))

proposal-preserves-id : ∀ ε → proposal-preserves ε (λ x → x)
proposal-preserves-id _ _ h = h

gateNT-accepts-neutral-id : ∀ s → s ≡ neutral → gateNT defaultIntTolerance (λ x → x) s ≡ just neutral
gateNT-accepts-neutral-id _ refl = refl

proposal-gate-functoriality-neutral-gate : gateNT defaultIntTolerance (λ x → x) neutral ≡ just neutral
proposal-gate-functoriality-neutral-gate = gateNT-accepts-neutral-id neutral refl

proposal-gate-functoriality-neutral-map :
  mapHom (λ x → x) (proposal-preserves-id defaultIntTolerance) (idHom defaultIntTolerance neutral neutral-admissible) ≡
  idHom defaultIntTolerance neutral (proposal-preserves-id defaultIntTolerance neutral neutral-admissible)
proposal-gate-functoriality-neutral-map = refl

proposal-preserves-const : ∀ ε t → is-admissible t ε → proposal-preserves ε (λ _ → t)
proposal-preserves-const _ _ ht _ _ = ht
