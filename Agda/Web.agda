-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- UMST-Formal: Web.agda
--
-- Twin of Lean/Web.lean and Coq/Web.v: the informational web state, its integrated discrepancy
-- D_web_int = fidelity − λ·complexity − μ·rendering, admissibility −ε ≤ D_web_int, the Landauer rendering floor taken
-- from the erase case of the one predicate SecondLaw (Process.agda), the gated Kleisli arrows and the monotone
-- accessibility and performance hooks.
--
-- Agda carries the scalars as rationals; the decimal fixtures of Lean (0.5, 0.6, 0.4) are the same rationals. An
-- erasure is carried by the entropy W / T its work dissipates (Process.atBath), and the entropy of the uniform bit
-- (ln 2, not rational) is the entropy drop ΔS of the erasure prior, as in Process.landauerBound; the n-bit floor
-- indexes the erasures by ℕ below n where Lean indexes them by Fin n, and scales by repeated addition.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Web where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥-elim)
open import Data.Integer using (+_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _<_)
open import Data.Nat.Properties using (n<1+n; m<n⇒m<1+n)
open import Data.Product using (_×_; _,_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _+_; _*_; _-_; -_; _/_; Positive; _≤?_)
open import Data.Rational.Properties
  using (≤-trans; ≤-reflexive; +-mono-≤; +-monoˡ-≤; +-inverseʳ; neg-antimono-≤)
open import Data.Unit using (⊤; tt)
open import Function using (_⇔_; mk⇔; Equivalence)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable using (⌊_⌋; True; False; toWitness; toWitnessFalse)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; subst₂; sym)

open import Process using (SecondLaw; erase; erasure; atBath; landauerBound)

-- Decided rational inequalities between closed terms.
≤-by-decision : ∀ p q → {True (p ≤? q)} → p ≤ q
≤-by-decision p q {t} = toWitness t

≰-by-decision : ∀ p q → {False (p ≤? q)} → ¬ (p ≤ q)
≰-by-decision p q {f} = toWitnessFalse f

defaultComplexityWeight : ℚ
defaultComplexityWeight = 1ℚ

defaultLandauerWeight : ℚ
defaultLandauerWeight = 1ℚ

defaultIntTolerance : ℚ
defaultIntTolerance = + 1 / 1000000000

record MonotoneHooks : Set where
  constructor hooks
  field
    accessibilityCoverage : ℚ
    perfBudgetConsumed    : ℚ

open MonotoneHooks

record WebStateTensor : Set where
  field
    intentFidelity    : ℚ
    complexityCost    : ℚ
    landauerRendering : ℚ
    complexityWeight  : ℚ
    landauerWeight    : ℚ
    monotone          : Maybe MonotoneHooks

open WebStateTensor

D-web-int : WebStateTensor → ℚ
D-web-int s = intentFidelity s - complexityWeight s * complexityCost s - landauerWeight s * landauerRendering s

is-admissible : WebStateTensor → ℚ → Set
is-admissible s ε = - ε ≤ D-web-int s

informational-second-law : WebStateTensor → ℚ → Set
informational-second-law s ε = is-admissible s ε

neutral : WebStateTensor
neutral = record { intentFidelity = 1ℚ ; complexityCost = 0ℚ ; landauerRendering = 0ℚ
                 ; complexityWeight = defaultComplexityWeight ; landauerWeight = defaultLandauerWeight
                 ; monotone = nothing }

heavyPresentation : WebStateTensor
heavyPresentation = record { intentFidelity = + 1 / 2 ; complexityCost = + 6 / 10 ; landauerRendering = + 1 / 2
                           ; complexityWeight = defaultComplexityWeight ; landauerWeight = defaultLandauerWeight
                           ; monotone = nothing }

D-web-int-neutral : D-web-int neutral ≡ 1ℚ
D-web-int-neutral = refl

D-web-int-heavy : D-web-int heavyPresentation ≡ - (+ 6 / 10)
D-web-int-heavy = refl

neutral-admissible : is-admissible neutral defaultIntTolerance
neutral-admissible = ≤-by-decision (- defaultIntTolerance) (D-web-int neutral)

heavy-inadmissible : ¬ is-admissible heavyPresentation defaultIntTolerance
heavy-inadmissible = ≰-by-decision (- defaultIntTolerance) (D-web-int heavyPresentation)

-- The Landauer rendering floor: a rendering erasure at temperature T with work W that obeys the erase case of the
-- one predicate against a prior removing ΔS nats (the uniform bit: ΔS = ln 2) costs at least T · ΔS.
web-rendering-single-bit-floor : ∀ T .{{_ : Positive T}} W (bits : ℚ) ΔS →
  SecondLaw (erase (atBath T W)) (erasure ΔS) → bits ≡ 1ℚ → T * ΔS ≤ W
web-rendering-single-bit-floor T W _ ΔS hSL _ = landauerBound T W ΔS hSL

-- Total work of the first n erasures, and n copies of a rational.
total-work : ℕ → (ℕ → ℚ) → ℚ
total-work zero    _ = 0ℚ
total-work (suc k) W = total-work k W + W k

times : ℕ → ℚ → ℚ
times zero    _ = 0ℚ
times (suc k) x = times k x + x

web-rendering-n-bit-floor : ∀ n T .{{_ : Positive T}} (W : ℕ → ℚ) ΔS →
  (∀ i → i < n → SecondLaw (erase (atBath T (W i))) (erasure ΔS)) →
  times n (T * ΔS) ≤ total-work n W
web-rendering-n-bit-floor zero    T W ΔS hSL = ≤-reflexive refl
web-rendering-n-bit-floor (suc k) T W ΔS hSL =
  +-mono-≤ (web-rendering-n-bit-floor k T W ΔS (λ i i<k → hSL i (m<n⇒m<1+n i<k)))
           (landauerBound T (W k) ΔS (hSL k (n<1+n k)))

landauer-rendering-embeds-physical : ∀ T .{{_ : Positive T}} W (bits : ℚ) ΔS →
  SecondLaw (erase (atBath T W)) (erasure ΔS) → bits ≡ 1ℚ → T * ΔS ≤ W
landauer-rendering-embeds-physical T W bits ΔS hSL hbit = web-rendering-single-bit-floor T W bits ΔS hSL hbit

D-web-int-nonneg-of-landauer-bound : ∀ s → 0ℚ ≤ intentFidelity s →
  complexityWeight s * complexityCost s ≤ intentFidelity s →
  landauerWeight s * landauerRendering s ≤ intentFidelity s - complexityWeight s * complexityCost s →
  0ℚ ≤ D-web-int s
D-web-int-nonneg-of-landauer-bound s _ _ h =
  subst (_≤ D-web-int s) (+-inverseʳ (landauerWeight s * landauerRendering s))
        (+-monoˡ-≤ (- (landauerWeight s * landauerRendering s)) h)

admissible-of-nonneg : ∀ s → 0ℚ ≤ D-web-int s → ∀ ε → 0ℚ ≤ ε → is-admissible s ε
admissible-of-nonneg s h ε hε = ≤-trans (neg-antimono-≤ hε) h

-- Kleisli arrows over web states.
WebKleisliArrow : Set
WebKleisliArrow = WebStateTensor → Maybe WebStateTensor

web-well-typed : ℚ → WebKleisliArrow → Set
web-well-typed ε f = ∀ s s' → f s ≡ just s' → is-admissible s' ε

decided : ∀ {A : Set} (d : Dec A) → (⌊ d ⌋ ≡ true) ⇔ A
decided (yes p) = mk⇔ (λ _ → p) (λ _ → refl)
decided (no ¬p) = mk⇔ (λ ()) (λ p → ⊥-elim (¬p p))

webGateCheck : WebStateTensor → ℚ → Bool
webGateCheck s ε = ⌊ (- ε) ≤? D-web-int s ⌋

gate-on : Bool → WebStateTensor → Maybe WebStateTensor
gate-on true  x = just x
gate-on false _ = nothing

gate-on-just : ∀ b x y → gate-on b x ≡ just y → (b ≡ true) × (x ≡ y)
gate-on-just true  x .x refl = refl , refl
gate-on-just false x y ()

makeWebGateArrow : ℚ → (WebStateTensor → WebStateTensor) → WebKleisliArrow
makeWebGateArrow ε propose s = gate-on (webGateCheck (propose s) ε) (propose s)

webGateCheck-true-iff : ∀ s ε → (webGateCheck s ε ≡ true) ⇔ is-admissible s ε
webGateCheck-true-iff s ε = decided ((- ε) ≤? D-web-int s)

makeWebGateArrow-well-typed : ∀ ε propose → web-well-typed ε (makeWebGateArrow ε propose)
makeWebGateArrow-well-typed ε propose s s' h with gate-on-just (webGateCheck (propose s) ε) (propose s) s' h
... | hb , hx = subst (λ z → is-admissible z ε) hx (Equivalence.to (webGateCheck-true-iff (propose s) ε) hb)

bind : Maybe WebStateTensor → WebKleisliArrow → Maybe WebStateTensor
bind nothing  _ = nothing
bind (just x) g = g x

webKleisliCompose : WebKleisliArrow → WebKleisliArrow → WebKleisliArrow
webKleisliCompose f g s = bind (f s) g

webKleisliCompose-well-typed : ∀ ε f g → web-well-typed ε f → web-well-typed ε g →
  web-well-typed ε (webKleisliCompose f g)
webKleisliCompose-well-typed ε f g _ hg s s'' = go (f s)
  where
    go : ∀ m → bind m g ≡ just s'' → is-admissible s'' ε
    go nothing  ()
    go (just x) e = hg x s'' e

web-kleisliCompose-well-typed : ∀ ε f g → web-well-typed ε f → web-well-typed ε g →
  web-well-typed ε (webKleisliCompose f g)
web-kleisliCompose-well-typed = webKleisliCompose-well-typed

monotoneBaseline : MonotoneHooks
monotoneBaseline = hooks 1ℚ 0ℚ

monotoneDegraded : MonotoneHooks
monotoneDegraded = hooks (+ 4 / 10) (+ 6 / 10)

monotone-hooks-in-bounds : MonotoneHooks → Set
monotone-hooks-in-bounds h =
  (0ℚ ≤ accessibilityCoverage h) × (accessibilityCoverage h ≤ 1ℚ) ×
  (0ℚ ≤ perfBudgetConsumed h) × (perfBudgetConsumed h ≤ 1ℚ)

monotone-transition-respects : MonotoneHooks → MonotoneHooks → Set
monotone-transition-respects prior next =
  monotone-hooks-in-bounds next × monotone-hooks-in-bounds prior ×
  (accessibilityCoverage prior ≤ accessibilityCoverage next) × (perfBudgetConsumed prior ≤ perfBudgetConsumed next)

respects-hooks : Maybe MonotoneHooks → Maybe MonotoneHooks → Set
respects-hooks (just p) (just n) = monotone-transition-respects p n
respects-hooks nothing  _        = ⊤
respects-hooks (just _) nothing  = ⊤

transition-respects-monotone : WebStateTensor → WebStateTensor → Set
transition-respects-monotone prior next = respects-hooks (monotone prior) (monotone next)

accessibility-monotonic : ∀ prior next → monotone-transition-respects prior next →
  accessibilityCoverage prior ≤ accessibilityCoverage next
accessibility-monotonic _ _ (_ , _ , a , _) = a

transition-respects-monotone-accessibility : ∀ prior next {p n} → monotone prior ≡ just p → monotone next ≡ just n →
  transition-respects-monotone prior next → accessibilityCoverage p ≤ accessibilityCoverage n
transition-respects-monotone-accessibility prior next {p} {n} hp hn h =
  accessibility-monotonic p n (subst₂ respects-hooks hp hn h)

perf-budget-monotonic : ∀ prior next → monotone-transition-respects prior next →
  perfBudgetConsumed prior ≤ perfBudgetConsumed next
perf-budget-monotonic _ _ (_ , _ , _ , q) = q

monotoneBaseline-in-bounds : monotone-hooks-in-bounds monotoneBaseline
monotoneBaseline-in-bounds = ≤-by-decision 0ℚ 1ℚ , ≤-by-decision 1ℚ 1ℚ , ≤-by-decision 0ℚ 0ℚ , ≤-by-decision 0ℚ 1ℚ

monotoneDegraded-in-bounds : monotone-hooks-in-bounds monotoneDegraded
monotoneDegraded-in-bounds =
  ≤-by-decision 0ℚ (+ 4 / 10) , ≤-by-decision (+ 4 / 10) 1ℚ , ≤-by-decision 0ℚ (+ 6 / 10) , ≤-by-decision (+ 6 / 10) 1ℚ

monotone-transition-transitive : ∀ h₀ h₁ h₂ → monotone-transition-respects h₀ h₁ →
  monotone-transition-respects h₁ h₂ → monotone-transition-respects h₀ h₂
monotone-transition-transitive _ _ _ (_ , hb₀ , a01 , p01) (hb₂ , _ , a12 , p12) =
  hb₂ , hb₀ , ≤-trans a01 a12 , ≤-trans p01 p12

monotone-orthogonal-to-admissibility :
  is-admissible neutral defaultIntTolerance × ¬ is-admissible heavyPresentation defaultIntTolerance ×
  monotone-hooks-in-bounds monotoneDegraded
monotone-orthogonal-to-admissibility = neutral-admissible , heavy-inadmissible , monotoneDegraded-in-bounds

neutralWithMonotone : WebStateTensor
neutralWithMonotone = record neutral { monotone = just monotoneBaseline }

D-web-int-neutralWithMonotone : D-web-int neutralWithMonotone ≡ D-web-int neutral
D-web-int-neutralWithMonotone = refl

neutral-with-monotone-admissible : is-admissible neutralWithMonotone defaultIntTolerance
neutral-with-monotone-admissible = neutral-admissible

monotone-transition-rejects-a11y-regression :
  ¬ monotone-transition-respects monotoneBaseline (hooks (+ 1 / 2) (perfBudgetConsumed monotoneBaseline))
monotone-transition-rejects-a11y-regression h =
  ≰-by-decision 1ℚ (+ 1 / 2) (accessibility-monotonic monotoneBaseline _ h)

transition-respects-monotone-trans-chained : ∀ s s' s'' {p m n} →
  monotone s ≡ just p → monotone s' ≡ just m → monotone s'' ≡ just n →
  transition-respects-monotone s s' → transition-respects-monotone s' s'' → transition-respects-monotone s s''
transition-respects-monotone-trans-chained s s' s'' {p} {m} {n} hp hm hn h01 h12 =
  subst₂ respects-hooks (sym hp) (sym hn)
    (monotone-transition-transitive p m n (subst₂ respects-hooks hp hm h01) (subst₂ respects-hooks hm hn h12))

web-monotone-well-typed : ℚ → WebKleisliArrow → Set
web-monotone-well-typed _ f = ∀ s s' → f s ≡ just s' → transition-respects-monotone s s'
