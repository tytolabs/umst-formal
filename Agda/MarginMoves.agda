-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# OPTIONS --safe #-}

-- | Margin-Driven Design Moves (FORMAL-MARGIN-MOVES-MONOTONE-AND-TERMINATING):
-- Agda (--safe) twin of Lean/MarginMoves.lean across all 14 laws.
module MarginMoves where

open import Data.Nat using (ℕ) renaming (_<_ to _<ℕ_)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (_⊎_)
open import Data.Rational using (ℚ; _+_; _-_; _*_; -_; _≤_; _<_; _⊓_; _⊔_; 0ℚ; 1ℚ; NonNegative; nonNegative)
import Data.Rational.Properties as ℚP
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver
open import Function using (id; _∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym; trans)

-- Normalised margin (cap - dem) * invScale (with invScale = 1 / scale > 0).
norm-margin : ℚ → ℚ → ℚ → ℚ
norm-margin cap dem invScale = (cap - dem) * invScale

-- 1. margin.strengthen_monotone
strengthen-monotone : ∀ cap cap' dem dem' invScale
  → 0ℚ ≤ invScale
  → cap ≤ cap'
  → dem' ≤ dem
  → norm-margin cap dem invScale ≤ norm-margin cap' dem' invScale
strengthen-monotone cap cap' dem dem' invScale hinv hcap hdem =
  ℚP.*-monoʳ-≤-nonNeg invScale ⦃ nonNegative hinv ⦄
    (ℚP.+-mono-≤ hcap (ℚP.neg-antimono-≤ hdem))

-- 2. margin.min_over_actions_monotone
min-over-actions-monotone : ∀ m1 m1' m2 m2'
  → m1 ≤ m1'
  → m2 ≤ m2'
  → (m1 ⊓ m2) ≤ (m1' ⊓ m2')
min-over-actions-monotone m1 m1' m2 m2' h1 h2 =
  ℚP.⊓-glb
    (ℚP.≤-trans (ℚP.p⊓q≤p m1 m2) h1)
    (ℚP.≤-trans (ℚP.p⊓q≤q m1 m2) h2)

-- Helpers: a ≤ b ↔ 0ℚ ≤ b - a
sub-nonneg : ∀ {a b} → a ≤ b → 0ℚ ≤ (b - a)
sub-nonneg {a} {b} h =
  subst (λ v → v ≤ b - a) (ℚP.+-inverseʳ a) (ℚP.+-monoˡ-≤ (- a) h)

nonneg-sub⇒≤ : ∀ {a b} → 0ℚ ≤ (b - a) → a ≤ b
nonneg-sub⇒≤ {a} {b} h =
  subst (λ v → a ≤ v)
    (solve 2 (λ x y → (y :- x) :+ x := y) refl a b)
    (subst (λ v → v ≤ (b - a) + a) (ℚP.+-identityˡ a) (ℚP.+-monoˡ-≤ a h))

-- 3. margin.design_barrier_invariant
design-barrier-invariant : ∀ h1 h2 h1' h2' a1 a2
  → 0ℚ ≤ h1 → 0ℚ ≤ h2
  → a1 ≤ 1ℚ → a2 ≤ 1ℚ
  → (1ℚ - a1) * h1 ≤ h1'
  → (1ℚ - a2) * h2 ≤ h2'
  → (1ℚ - (a1 ⊔ a2)) * (h1 ⊓ h2) ≤ (h1' ⊓ h2')
design-barrier-invariant h1 h2 h1' h2' a1 a2 hh1 hh2 ha1 ha2 hs1 hs2 =
  let
    hmax≤1 : (a1 ⊔ a2) ≤ 1ℚ
    hmax≤1 = ℚP.⊔-lub ha1 ha2

    h1-a≥0 : 0ℚ ≤ (1ℚ - (a1 ⊔ a2))
    h1-a≥0 = sub-nonneg hmax≤1

    hle1 : (1ℚ - (a1 ⊔ a2)) * (h1 ⊓ h2) ≤ h1'
    hle1 = ℚP.≤-trans
      (ℚP.*-monoˡ-≤-nonNeg (1ℚ - (a1 ⊔ a2)) ⦃ nonNegative h1-a≥0 ⦄ (ℚP.p⊓q≤p h1 h2))
      (ℚP.≤-trans
        (ℚP.*-monoʳ-≤-nonNeg h1 ⦃ nonNegative hh1 ⦄ (ℚP.+-monoʳ-≤ 1ℚ (ℚP.neg-antimono-≤ (ℚP.p≤p⊔q a1 a2))))
        hs1)

    hle2 : (1ℚ - (a1 ⊔ a2)) * (h1 ⊓ h2) ≤ h2'
    hle2 = ℚP.≤-trans
      (ℚP.*-monoˡ-≤-nonNeg (1ℚ - (a1 ⊔ a2)) ⦃ nonNegative h1-a≥0 ⦄ (ℚP.p⊓q≤q h1 h2))
      (ℚP.≤-trans
        (ℚP.*-monoʳ-≤-nonNeg h2 ⦃ nonNegative hh2 ⦄ (ℚP.+-monoʳ-≤ 1ℚ (ℚP.neg-antimono-≤ (subst (λ v → a2 ≤ v) (ℚP.⊔-comm a2 a1) (ℚP.p≤p⊔q a2 a1)))))
        hs2)
  in ℚP.⊓-glb hle1 hle2

-- 4. architecture.lex_measure_decreases
Lex3Lt : (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → Set
Lex3Lt (v' , n' , c') (v , n , c) =
  (v' <ℕ v) ⊎ ((v' ≡ v) × (n' <ℕ n)) ⊎ ((v' ≡ v) × (n' ≡ n) × (c' <ℕ c))

lex-measure-decreases : ∀ v n c v' n' c'
  → (v' <ℕ v) ⊎ ((v' ≡ v) × (n' <ℕ n)) ⊎ ((v' ≡ v) × (n' ≡ n) × (c' <ℕ c))
  → Lex3Lt (v' , n' , c') (v , n , c)
lex-measure-decreases _ _ _ _ _ _ h = h

-- 5. gsm_composition.subcombination_secondLaw
subcombination-secondLaw : ∀ d1 d2 g
  → 0ℚ ≤ d1 → 0ℚ ≤ d2 → 0ℚ ≤ g
  → (0ℚ ≤ d1 + g) × (0ℚ ≤ (d1 + d2) + g)
subcombination-secondLaw d1 d2 g hd1 hd2 hg =
  ( ℚP.+-mono-≤ hd1 hg
  , ℚP.+-mono-≤ (ℚP.+-mono-≤ hd1 hd2) hg
  )

-- 6. laminate.symmetric_B_zero
symmetric-B-zero : ∀ q z h
  → q * ((z + h) * (z + h) - z * z)
    + q * ((- z) * (- z) - (- (z + h)) * (- (z + h)))
    ≡ 0ℚ
symmetric-B-zero = solve 3 (λ q z h →
  q :* ((z :+ h) :* (z :+ h) :- z :* z)
  :+ q :* ((:- z) :* (:- z) :- (:- (z :+ h)) :* (:- (z :+ h)))
  := con 0ℚ) refl

-- 7. laminate.balanced_A16_zero
balanced-A16-zero : ∀ h q16
  → h * q16 + h * (- q16) ≡ 0ℚ
balanced-A16-zero = solve 2 (λ h q16 →
  h :* q16 :+ h :* (:- q16) := con 0ℚ) refl

mul-nonneg : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
mul-nonneg {a} {b} ha hb =
  subst (λ v → v ≤ a * b) (ℚP.*-zeroʳ a) (ℚP.*-monoˡ-≤-nonNeg a ⦃ nonNegative ha ⦄ hb)

-- Helper: square is non-negative in ℚ
sq-nonneg : ∀ u → 0ℚ ≤ u * u
sq-nonneg u with ℚP.≤-total 0ℚ u
... | Data.Sum.inj₁ 0≤u = mul-nonneg 0≤u 0≤u
... | Data.Sum.inj₂ u≤0 =
  let
    0≤-u : 0ℚ ≤ (- u)
    0≤-u = ℚP.neg-antimono-≤ u≤0
    eq : (- u) * (- u) ≡ u * u
    eq = solve 1 (λ x → (:- x) :* (:- x) := x :* x) refl u
  in subst (λ v → 0ℚ ≤ v) eq (mul-nonneg 0≤-u 0≤-u)

-- 8. contact.hertz_energy_convex
hertz-energy-convex : ∀ k t x y
  → 0ℚ ≤ k → 0ℚ ≤ t → t ≤ 1ℚ
  → (0ℚ ≤ k * (x * x))
    × (k * ((t * x + (1ℚ - t) * y) * (t * x + (1ℚ - t) * y))
       ≤ t * (k * (x * x)) + (1ℚ - t) * (k * (y * y)))
hertz-energy-convex k t x y hk ht0 ht1 =
  let
    hnonneg : 0ℚ ≤ k * (x * x)
    hnonneg = mul-nonneg hk (sq-nonneg x)

    gap-eq
      : t * (k * (x * x)) + (1ℚ - t) * (k * (y * y))
        - k * ((t * x + (1ℚ - t) * y) * (t * x + (1ℚ - t) * y))
        ≡ k * ((t * (1ℚ - t)) * ((x - y) * (x - y)))
    gap-eq = solve 4 (λ k' t' x' y' →
      t' :* (k' :* (x' :* x')) :+ (con 1ℚ :- t') :* (k' :* (y' :* y'))
      :- k' :* ((t' :* x' :+ (con 1ℚ :- t') :* y') :* (t' :* x' :+ (con 1ℚ :- t') :* y'))
      := k' :* ((t' :* (con 1ℚ :- t')) :* ((x' :- y') :* (x' :- y')))) refl k t x y

    gap≥0 : 0ℚ ≤ k * ((t * (1ℚ - t)) * ((x - y) * (x - y)))
    gap≥0 = mul-nonneg hk
      (mul-nonneg
        (mul-nonneg ht0 (sub-nonneg ht1))
        (sq-nonneg (x - y)))

    diff≥0
      : 0ℚ ≤ t * (k * (x * x)) + (1ℚ - t) * (k * (y * y))
             - k * ((t * x + (1ℚ - t) * y) * (t * x + (1ℚ - t) * y))
    diff≥0 = subst (λ v → 0ℚ ≤ v) (sym gap-eq) gap≥0
  in (hnonneg , nonneg-sub⇒≤ diff≥0)

-- Sheaf restriction
restrict : ∀ {P Q S : Set} → (P → Q) → (Q → S) → (P → S)
restrict f s = λ p → s (f p)

-- 9. sheaf.restrict_id
restrict-id : ∀ {P S : Set} (s : P → S) → restrict id s ≡ s
restrict-id s = refl

-- 10. sheaf.restrict_comp
restrict-comp : ∀ {P Q R S : Set} (f : P → Q) (g : Q → R) (s : R → S)
  → restrict (g ∘ f) s ≡ restrict f (restrict g s)
restrict-comp f g s = refl

-- 11. margin.coarsen_conservative
coarsen-conservative : ∀ cap demFine demCoarseHi invScale
  → 0ℚ ≤ invScale
  → demFine ≤ demCoarseHi
  → norm-margin cap demCoarseHi invScale ≤ norm-margin cap demFine invScale
coarsen-conservative cap demFine demCoarseHi invScale hinv henc =
  strengthen-monotone cap cap demCoarseHi demFine invScale hinv ℚP.≤-refl henc

-- 12. lifecycle.min_over_stages_monotone
min-over-stages-monotone : ∀ s1 s1' s2 s2'
  → s1 ≤ s1'
  → s2 ≤ s2'
  → (s1 ⊓ s2) ≤ (s1' ⊓ s2')
min-over-stages-monotone = min-over-actions-monotone

-- 13. lifecycle.handoff_chain_secondLaw
handoff-chain-secondLaw : ∀ d1 d2
  → 0ℚ ≤ d1 → 0ℚ ≤ d2
  → 0ℚ ≤ d1 + d2
handoff-chain-secondLaw d1 d2 h1 h2 = ℚP.+-mono-≤ h1 h2

-- 14. margin.tolerance_ball_admissible
tolerance-ball-admissible : ∀ lo m
  → 0ℚ ≤ lo → lo ≤ m
  → 0ℚ ≤ m
tolerance-ball-admissible lo m hlo henc = ℚP.≤-trans hlo henc
