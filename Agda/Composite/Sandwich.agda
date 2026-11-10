-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- Composite.Sandwich — the stiffnesses of a sandwich panel (twin of Lean/Composite/Sandwich.lean and
-- Coq/Composite/Sandwich.v).
--
-- Agda carries quantities as rationals and clears denominators, as Constants.SecondLawElastic does:
--  * face-integral: with p = d + t = 2b and m = d − t = 2a for the face [a, b] = [d/2 − t/2, d/2 + t/2], the
--    antiderivative z³/3 gives 2·E·(F(b) − F(a)) = E·(p³ − m³)/12, and D = E·t·d²/2 + E·t³/6 = (6·E·t·d² + 2·E·t³)/12,
--    so the identity is E·(p³ − m³) = 12·D, with 12·D written as a sum of six and two terms (a Definition: its
--    statement carries no SecondLaw case);
--  * shear-energy-equivalent: S·t_c = G·d² and τ·d = Q give τ²·t_c·S = G·Q², the cleared form of
--    τ²·t_c/(2G) = Q²/(2S) (a Definition);
--  * psi-convex-gap and psi-convex: ψ = ½·D·κ² + ½·S·γ² lies below its chords for D, S ≥ 0, and ψ(0, 0) = 0;
--  * bending-nonneg, shear-nonneg: E, G ≥ 0 give D, S ≥ 0;
--  * bending-shear-nonneg-of-secondLaw: a panel whose energy relaxes passively from every curvature and shear
--    strain has D ≥ 0 and S ≥ 0 (a Bound by SecondLaw through the passive route).
------------------------------------------------------------------------

module Composite.Sandwich where

open import Data.Product using (_×_; _,_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; ½; _≤_; _+_; _*_; _-_; Positive; NonNegative; nonNegative; nonPositive)
open import Data.Rational.Properties using (*-cancelʳ-≤-pos; *-zeroˡ; *-zeroʳ; +-mono-≤; +-monoʳ-≤; +-identityʳ; <-cmp; <⇒≤;
  nonNegative⁻¹; nonNeg*nonNeg⇒nonNeg; *-monoˡ-≤-nonPos; ≤-reflexive; positive⁻¹)
open import Data.Rational.Solver using (module +-*-Solver)
open import Relation.Binary using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Process using (SecondLaw; transition)
open import Concrete.Gate using (mkState)
open import Function.Bundles using (Equivalence)
open import Convex.PassiveRoute using (MassBall; passive-secondLaw-⇔; passiveBalance-released)
open import Constants.SecondLawElastic using (relaxation; twoMode-stiffness-nonneg)

open +-*-Solver

-- 12·D as a sum of six terms E·t·d² and two terms E·t³.
twelveBending : ℚ → ℚ → ℚ → ℚ
twelveBending E t d =
  (E * t * (d * d) + E * t * (d * d) + E * t * (d * d)) + (E * t * (d * d) + E * t * (d * d) + E * t * (d * d))
  + (E * (t * t * t) + E * (t * t * t))

-- Face integral (sandwich.face_integral), denominators cleared: E·((d+t)³ − (d−t)³) = 12·D.
face-integral : ∀ E t d →
  E * ((d + t) * (d + t) * (d + t) - (d - t) * (d - t) * (d - t)) ≡ twelveBending E t d
face-integral = solve 3
  (λ E t d → E :* ((d :+ t) :* (d :+ t) :* (d :+ t) :- (d :- t) :* (d :- t) :* (d :- t))
    := (E :* t :* (d :* d) :+ E :* t :* (d :* d) :+ E :* t :* (d :* d)) :+
       (E :* t :* (d :* d) :+ E :* t :* (d :* d) :+ E :* t :* (d :* d)) :+
       (E :* (t :* t :* t) :+ E :* (t :* t :* t))) refl

-- Shear energy equivalence (sandwich.shear_energy_equivalent), cleared: S·t_c = G·d² and τ·d = Q give
-- τ²·t_c·S = G·Q², which is τ²·t_c/(2G) = Q²/(2S).
shear-energy-equivalent : ∀ G d tc S τ q → S * tc ≡ G * (d * d) → τ * d ≡ q →
  τ * τ * tc * S ≡ G * (q * q)
shear-energy-equivalent G d tc S τ q hS hτ =
  trans (step1 τ tc S) (trans (cong (τ * τ *_) hS) (trans (step2 τ G d) (cong (λ x → G * (x * x)) hτ)))
  where
    step1 : ∀ τ tc S → τ * τ * tc * S ≡ τ * τ * (S * tc)
    step1 = solve 3 (λ τ tc S → τ :* τ :* tc :* S := τ :* τ :* (S :* tc)) refl
    step2 : ∀ τ G d → τ * τ * (G * (d * d)) ≡ G * ((τ * d) * (τ * d))
    step2 = solve 3 (λ τ G d → τ :* τ :* (G :* (d :* d)) := G :* ((τ :* d) :* (τ :* d))) refl

-- The elastic energy of curvature k and shear strain g.
psi : ℚ → ℚ → ℚ → ℚ → ℚ
psi D S k g = ½ * D * (k * k) + ½ * S * (g * g)

-- ψ(0, 0) = 0.
psi-zero : ∀ D S → psi D S 0ℚ 0ℚ ≡ 0ℚ
psi-zero D S = trans (cong₂ _+_ (*-zeroʳ (½ * D)) (*-zeroʳ (½ * S))) refl

-- The convexity gap of ψ for the weight l (h stands for the common factor ½).
psi-convex-gap : ∀ h D S l k1 g1 k2 g2 →
  l * (h * D * (k1 * k1) + h * S * (g1 * g1)) + (1ℚ - l) * (h * D * (k2 * k2) + h * S * (g2 * g2))
  - (h * D * ((l * k1 + (1ℚ - l) * k2) * (l * k1 + (1ℚ - l) * k2))
     + h * S * ((l * g1 + (1ℚ - l) * g2) * (l * g1 + (1ℚ - l) * g2)))
  ≡ h * (l * (1ℚ - l)) * (D * ((k1 - k2) * (k1 - k2)) + S * ((g1 - g2) * (g1 - g2)))
psi-convex-gap = solve 8
  (λ h D S l k1 g1 k2 g2 →
    l :* (h :* D :* (k1 :* k1) :+ h :* S :* (g1 :* g1)) :+ (con 1ℚ :- l) :* (h :* D :* (k2 :* k2) :+ h :* S :* (g2 :* g2))
    :- (h :* D :* ((l :* k1 :+ (con 1ℚ :- l) :* k2) :* (l :* k1 :+ (con 1ℚ :- l) :* k2))
        :+ h :* S :* ((l :* g1 :+ (con 1ℚ :- l) :* g2) :* (l :* g1 :+ (con 1ℚ :- l) :* g2)))
    := h :* (l :* (con 1ℚ :- l)) :* (D :* ((k1 :- k2) :* (k1 :- k2)) :+ S :* ((g1 :- g2) :* (g1 :- g2)))) refl

private
  -- a ≤ b when b is a plus a nonnegative d.
  le-by : ∀ a b d → 0ℚ ≤ d → b ≡ a + d → a ≤ b
  le-by a b d h eq = subst (a ≤_) (sym eq) (subst (_≤ a + d) (+-identityʳ a) (+-monoʳ-≤ a h))

  mul-nonneg : ∀ a b → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  mul-nonneg a b ha hb = nonNegative⁻¹ (a * b) {{nonNeg*nonNeg⇒nonNeg a {{nonNegative ha}} b {{nonNegative hb}}}}

  sq-nonneg : ∀ x → 0ℚ ≤ x * x
  sq-nonneg x with <-cmp x 0ℚ
  ... | tri< x<0 _ _ = subst (_≤ x * x) (*-zeroʳ x) (*-monoˡ-≤-nonPos x {{nonPositive (<⇒≤ x<0)}} (<⇒≤ x<0))
  ... | tri≈ _ x≡0 _ = ≤-reflexive (sym (trans (cong₂ _*_ x≡0 x≡0) (*-zeroˡ 0ℚ)))
  ... | tri> _ _ 0<x = mul-nonneg x x (<⇒≤ 0<x) (<⇒≤ 0<x)

  nonneg-sum : ∀ x y → 0ℚ ≤ x → 0ℚ ≤ y → 0ℚ ≤ x + y
  nonneg-sum x y hx hy = +-mono-≤ hx hy

  -- A nonnegative product with a positive right factor has a nonnegative left factor.
  cancelʳ : ∀ c r .{{_ : Positive r}} → 0ℚ ≤ c * r → 0ℚ ≤ c
  cancelʳ c r h = *-cancelʳ-≤-pos r (subst (_≤ c * r) (sym (*-zeroˡ r)) h)

-- Convexity (sandwich.passive_bounds): for D, S ≥ 0 and l(1−l) ≥ 0, ψ lies below its chords.
psi-convex : ∀ D S l k1 g1 k2 g2 → 0ℚ ≤ D → 0ℚ ≤ S → 0ℚ ≤ l * (1ℚ - l) →
  psi D S (l * k1 + (1ℚ - l) * k2) (l * g1 + (1ℚ - l) * g2) ≤ l * psi D S k1 g1 + (1ℚ - l) * psi D S k2 g2
psi-convex D S l k1 g1 k2 g2 hD hS hl = le-by B A X hX eq
  where
    A = l * psi D S k1 g1 + (1ℚ - l) * psi D S k2 g2
    B = psi D S (l * k1 + (1ℚ - l) * k2) (l * g1 + (1ℚ - l) * g2)
    X = ½ * (l * (1ℚ - l)) * (D * ((k1 - k2) * (k1 - k2)) + S * ((g1 - g2) * (g1 - g2)))
    half≥0 : 0ℚ ≤ ½
    half≥0 = <⇒≤ (positive⁻¹ ½)
    hX : 0ℚ ≤ X
    hX = mul-nonneg (½ * (l * (1ℚ - l))) _ (mul-nonneg ½ _ half≥0 hl)
           (nonneg-sum _ _ (mul-nonneg D _ hD (sq-nonneg (k1 - k2))) (mul-nonneg S _ hS (sq-nonneg (g1 - g2))))
    split : ∀ a b → a ≡ b + (a - b)
    split = solve 2 (λ a b → a := b :+ (a :- b)) refl
    eq : A ≡ B + X
    eq = trans (split A B) (cong (B +_) (psi-convex-gap ½ D S l k1 g1 k2 g2))

-- Forward signs (sandwich.passive_bounds): E ≥ 0 and t ≥ 0 give 12·D ≥ 0.
bending-nonneg : ∀ E t d → 0ℚ ≤ E → 0ℚ ≤ t → 0ℚ ≤ twelveBending E t d
bending-nonneg E t d hE ht =
  nonneg-sum _ _ (nonneg-sum _ _ (nonneg-sum _ _ (nonneg-sum _ _ a a) a) (nonneg-sum _ _ (nonneg-sum _ _ a a) a))
    (nonneg-sum _ _ b b)
  where
    a : 0ℚ ≤ E * t * (d * d)
    a = mul-nonneg (E * t) (d * d) (mul-nonneg E t hE ht) (sq-nonneg d)
    b : 0ℚ ≤ E * (t * t * t)
    b = mul-nonneg E (t * t * t) hE (mul-nonneg (t * t) t (sq-nonneg t) ht)

-- Forward signs: G ≥ 0, t_c > 0 and S·t_c = G·d² give S ≥ 0.
shear-nonneg : ∀ G d tc S .{{_ : Positive tc}} → 0ℚ ≤ G → S * tc ≡ G * (d * d) → 0ℚ ≤ S
shear-nonneg G d tc S hG hS = cancelʳ S tc (subst (0ℚ ≤_) (sym hS) (mul-nonneg G (d * d) hG (sq-nonneg d)))

-- Backward bound (sandwich.passive_bounds): a panel whose energy relaxes passively from every curvature and shear
-- strain has D ≥ 0 and S ≥ 0.
bending-shear-nonneg-of-secondLaw : ∀ ρ ρ' D S →
  (∀ k g → SecondLaw transition (relaxation ρ ρ' (psi D S k g))) → (0ℚ ≤ D) × (0ℚ ≤ S)
bending-shear-nonneg-of-secondLaw ρ ρ' D S h = twoMode-stiffness-nonneg ρ ρ' D S h

-- Forward (sandwich.passive_bounds): inside the mass ball the relaxation of ψ to the natural state is a SecondLaw
-- step when D, S ≥ 0 (the passive route).
relaxation-secondLaw : ∀ ρ ρ' D S k g → 0ℚ ≤ D → 0ℚ ≤ S →
  MassBall (mkState ρ (psi D S k g) 0ℚ 0ℚ) (mkState ρ' 0ℚ 0ℚ 0ℚ) →
  SecondLaw transition (relaxation ρ ρ' (psi D S k g))
relaxation-secondLaw ρ ρ' D S k g hD hS m =
  Equivalence.from (passive-secondLaw-⇔ (passiveBalance-released m)) (subst (0ℚ ≤_) (sym (e (psi D S k g))) hψ)
  where
    e : ∀ x → x - 0ℚ ≡ x
    e = solve 1 (λ x → x :- con 0ℚ := x) refl
    half≥0 : 0ℚ ≤ ½
    half≥0 = <⇒≤ (positive⁻¹ ½)
    hψ : 0ℚ ≤ psi D S k g
    hψ = nonneg-sum _ _ (mul-nonneg (½ * D) (k * k) (mul-nonneg ½ D half≥0 hD) (sq-nonneg k))
                        (mul-nonneg (½ * S) (g * g) (mul-nonneg ½ S half≥0 hS) (sq-nonneg g))

-- Passive bounds (sandwich.passive_bounds), the six statements in one: ψ(0, 0) = 0; for D, S ≥ 0 and l(1−l) ≥ 0, ψ
-- lies below its chords; E, G ≥ 0, t ≥ 0 and S·t_c = G·d² give 12·D ≥ 0 and S ≥ 0; inside the mass ball the
-- relaxation of ψ is a SecondLaw step when D, S ≥ 0; and a panel whose energy relaxes passively from every curvature
-- and shear strain has D ≥ 0 and S ≥ 0.
passive-bounds : ∀ ρ ρ' D S →
  (psi D S 0ℚ 0ℚ ≡ 0ℚ)
  × ((0ℚ ≤ D → 0ℚ ≤ S → ∀ l k1 g1 k2 g2 → 0ℚ ≤ l * (1ℚ - l) →
      psi D S (l * k1 + (1ℚ - l) * k2) (l * g1 + (1ℚ - l) * g2) ≤ l * psi D S k1 g1 + (1ℚ - l) * psi D S k2 g2)
  × ((∀ E t d → 0ℚ ≤ E → 0ℚ ≤ t → 0ℚ ≤ twelveBending E t d)
  × ((∀ G d tc S' .{{_ : Positive tc}} → 0ℚ ≤ G → S' * tc ≡ G * (d * d) → 0ℚ ≤ S')
  × ((0ℚ ≤ D → 0ℚ ≤ S → ∀ k g → MassBall (mkState ρ (psi D S k g) 0ℚ 0ℚ) (mkState ρ' 0ℚ 0ℚ 0ℚ) →
      SecondLaw transition (relaxation ρ ρ' (psi D S k g)))
  × ((∀ k g → SecondLaw transition (relaxation ρ ρ' (psi D S k g))) → (0ℚ ≤ D) × (0ℚ ≤ S))))))
passive-bounds ρ ρ' D S =
  psi-zero D S
  , (λ hD hS l k1 g1 k2 g2 hl → psi-convex D S l k1 g1 k2 g2 hD hS hl)
  , bending-nonneg
  , (λ G d tc S' hG hS → shear-nonneg G d tc S' hG hS)
  , (λ hD hS k g m → relaxation-secondLaw ρ ρ' D S k g hD hS m)
  , bending-shear-nonneg-of-secondLaw ρ ρ' D S
