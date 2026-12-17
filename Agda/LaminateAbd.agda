-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# OPTIONS --safe #-}

-- | LaminateAbd (CONTINUUM-PLY-PSI-TWILL-ABD):
-- Agda (--safe) twin of all 12 theorems in Lean/LaminateAbd.lean.
module LaminateAbd where

open import Data.List using (List; []; _∷_)
open import Data.Product using (_×_; _,_)
open import Data.Rational using (ℚ; _+_; _-_; _*_; -_; _≤_; 0ℚ; 1ℚ; NonNegative; nonNegative)
import Data.Rational.Properties as ℚP
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)

record HalfPly : Set where
  constructor mkHalfPly
  field
    plyQ : ℚ
    plyH : ℚ

open HalfPly

twiceBUpper : List HalfPly → ℚ → ℚ
twiceBUpper [] _ = 0ℚ
twiceBUpper (p ∷ ps) z =
  plyQ p * ((z + plyH p) * (z + plyH p) - z * z)
  + twiceBUpper ps (z + plyH p)

twiceBLower : List HalfPly → ℚ → ℚ
twiceBLower [] _ = 0ℚ
twiceBLower (p ∷ ps) z =
  plyQ p * ((- z) * (- z) - (- (z + plyH p)) * (- (z + plyH p)))
  + twiceBLower ps (z + plyH p)

twicePsiQ : ℚ → ℚ → ℚ
twicePsiQ k x = k * x * x

crossQ : ℚ → ℚ → ℚ → ℚ
crossQ k x y = x * (k * y)

laminateTwicePsiQ : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ
laminateTwicePsiQ a b d e k =
  a * e * e + (1ℚ + 1ℚ) * b * e * k + d * k * k

-- Helpers
sub-nonneg : ∀ {a b} → a ≤ b → 0ℚ ≤ (b - a)
sub-nonneg {a} {b} h =
  subst (λ v → v ≤ b - a) (ℚP.+-inverseʳ a) (ℚP.+-monoˡ-≤ (- a) h)

nonneg-sub⇒≤ : ∀ {a b} → 0ℚ ≤ (b - a) → a ≤ b
nonneg-sub⇒≤ {a} {b} h =
  subst (λ v → a ≤ v)
    (solve 2 (λ x y → (y :- x) :+ x := y) refl a b)
    (subst (λ v → v ≤ (b - a) + a) (ℚP.+-identityˡ a) (ℚP.+-monoˡ-≤ a h))

mul-nonneg : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
mul-nonneg {a} {b} ha hb =
  subst (λ v → v ≤ a * b) (ℚP.*-zeroʳ a) (ℚP.*-monoˡ-≤-nonNeg a ⦃ nonNegative ha ⦄ hb)

sq-nonneg : ∀ u → 0ℚ ≤ u * u
sq-nonneg u with ℚP.≤-total 0ℚ u
... | inj₁ 0≤u = mul-nonneg 0≤u 0≤u
... | inj₂ u≤0 =
  let 0≤-u = ℚP.neg-antimono-≤ u≤0
      eq : (- u) * (- u) ≡ u * u
      eq = solve 1 (λ x → (:- x) :* (:- x) := x :* x) refl u
  in subst (λ v → 0ℚ ≤ v) eq (mul-nonneg 0≤-u 0≤-u)

-- 1. laminate_abd.twiceB_pair_cancels
twiceB-pair-cancels : ∀ p z → plyQ p * ((z + plyH p) * (z + plyH p) - z * z) + plyQ p * ((- z) * (- z) - (- (z + plyH p)) * (- (z + plyH p))) ≡ 0ℚ
twiceB-pair-cancels (mkHalfPly q h) z =
  solve 3 (λ q' h' z' →
    q' :* ((z' :+ h') :* (z' :+ h') :- z' :* z')
    :+ q' :* ((:- z') :* (:- z') :- (:- (z' :+ h')) :* (:- (z' :+ h')))
    := con 0ℚ) refl q h z

-- 2. laminate_abd.abd_symmetric_B_zero
abd-symmetric-B-zero : ∀ half z → twiceBUpper half z + twiceBLower half z ≡ 0ℚ
abd-symmetric-B-zero [] z = solve 0 (con 0ℚ :+ con 0ℚ := con 0ℚ) refl
abd-symmetric-B-zero (p ∷ ps) z =
  let
    ih = abd-symmetric-B-zero ps (z + plyH p)
    pair = twiceB-pair-cancels p z
    u = plyQ p * ((z + plyH p) * (z + plyH p) - z * z)
    l = plyQ p * ((- z) * (- z) - (- (z + plyH p)) * (- (z + plyH p)))
    ru = twiceBUpper ps (z + plyH p)
    rl = twiceBLower ps (z + plyH p)
    rearr : (u + ru) + (l + rl) ≡ (u + l) + (ru + rl)
    rearr = solve 4 (λ a b c d → (a :+ b) :+ (c :+ d) := (a :+ c) :+ (b :+ d)) refl u ru l rl
    step1 : (u + ru) + (l + rl) ≡ 0ℚ + (ru + rl)
    step1 = subst (λ v → (u + ru) + (l + rl) ≡ v + (ru + rl)) pair rearr
    step2 : (u + ru) + (l + rl) ≡ 0ℚ + 0ℚ
    step2 = subst (λ v → (u + ru) + (l + rl) ≡ 0ℚ + v) ih step1
  in subst (λ v → (u + ru) + (l + rl) ≡ v) (ℚP.+-identityˡ 0ℚ) step2

-- 3. laminate_abd.abd_symmetric_odd_B_zero
abd-symmetric-odd-B-zero : ∀ half qMid m → twiceBUpper half m + qMid * (m * m - (- m) * (- m)) + twiceBLower half m ≡ 0ℚ
abd-symmetric-odd-B-zero half qMid m =
  let
    heven = abd-symmetric-B-zero half m
    hmid : qMid * (m * m - (- m) * (- m)) ≡ 0ℚ
    hmid = solve 2 (λ q m' → q :* (m' :* m' :- (:- m') :* (:- m')) := con 0ℚ) refl qMid m
    u = twiceBUpper half m
    mid = qMid * (m * m - (- m) * (- m))
    l = twiceBLower half m
    rearr : (u + mid) + l ≡ (u + l) + mid
    rearr = solve 3 (λ a b c → (a :+ b) :+ c := (a :+ c) :+ b) refl u mid l
    step1 : (u + mid) + l ≡ 0ℚ + mid
    step1 = subst (λ v → (u + mid) + l ≡ v + mid) heven rearr
    step2 : (u + mid) + l ≡ 0ℚ + 0ℚ
    step2 = subst (λ v → (u + mid) + l ≡ 0ℚ + v) hmid step1
  in subst (λ v → (u + mid) + l ≡ v) (ℚP.+-identityˡ 0ℚ) step2

-- 4. laminate_abd.twicePsi_zero
twicePsi-zero : ∀ k → twicePsiQ k 0ℚ ≡ 0ℚ
twicePsi-zero k = solve 1 (λ k' → k' :* con 0ℚ :* con 0ℚ := con 0ℚ) refl k

-- 5. laminate_abd.cross_symm
cross-symm : ∀ k x y → crossQ k y x ≡ crossQ k x y
cross-symm k x y = solve 3 (λ k' x' y' → y' :* (k' :* x') := x' :* (k' :* y')) refl k x y

-- 6. laminate_abd.twicePsi_add
twicePsi-add : ∀ k x y → twicePsiQ k (x + y) ≡ twicePsiQ k x + twicePsiQ k y + (1ℚ + 1ℚ) * crossQ k x y
twicePsi-add k x y =
  solve 3 (λ k' x' y' →
    k' :* (x' :+ y') :* (x' :+ y')
    := k' :* x' :* x' :+ k' :* y' :* y' :+ (con 1ℚ :+ con 1ℚ) :* (x' :* (k' :* y'))) refl k x y

-- 7. laminate_abd.cross_smul
cross-smul : ∀ k a b x y → crossQ k (a * x) (b * y) ≡ a * b * crossQ k x y
cross-smul k a b x y =
  solve 5 (λ k' a' b' x' y' →
    (a' :* x') :* (k' :* (b' :* y'))
    := a' :* b' :* (x' :* (k' :* y'))) refl k a b x y

-- 8. laminate_abd.twicePsi_smul
twicePsi-smul : ∀ k a x → twicePsiQ k (a * x) ≡ a * a * twicePsiQ k x
twicePsi-smul k a x =
  solve 3 (λ k' a' x' →
    k' :* (a' :* x') :* (a' :* x')
    := a' :* a' :* (k' :* x' :* x')) refl k a x

-- 9. laminate_abd.twicePsi_chord_gap
twicePsi-chord-gap : ∀ k t x y → t * twicePsiQ k x + (1ℚ - t) * twicePsiQ k y - twicePsiQ k (t * x + (1ℚ - t) * y) ≡ t * (1ℚ - t) * twicePsiQ k (x - y)
twicePsi-chord-gap k t x y =
  solve 4 (λ k' t' x' y' →
    t' :* (k' :* x' :* x') :+ (con 1ℚ :- t') :* (k' :* y' :* y')
    :- k' :* (t' :* x' :+ (con 1ℚ :- t') :* y') :* (t' :* x' :+ (con 1ℚ :- t') :* y')
    := t' :* (con 1ℚ :- t') :* (k' :* (x' :- y') :* (x' :- y'))) refl k t x y

-- 10. laminate_abd.abd_block_symm
abd-block-symm : ∀ (a12 a21 b11 d12 d21 : ℚ) → a12 ≡ a21 → d12 ≡ d21 → (a21 ≡ a12) × (b11 ≡ b11) × (d21 ≡ d12)
abd-block-symm _ _ _ _ _ ha hd = (sym ha , refl , sym hd)

-- 11. laminate_abd.abd_chord_convex
abd-chord-convex : ∀ k t x y → 0ℚ ≤ k → 0ℚ ≤ t → t ≤ 1ℚ → twicePsiQ k (t * x + (1ℚ - t) * y) ≤ t * twicePsiQ k x + (1ℚ - t) * twicePsiQ k y
abd-chord-convex k t x y hk ht0 ht1 =
  let
    hgap = twicePsi-chord-gap k t x y
    hassoc : k * ((x - y) * (x - y)) ≡ twicePsiQ k (x - y)
    hassoc = solve 3 (λ k' x' y' → k' :* ((x' :- y') :* (x' :- y')) := k' :* (x' :- y') :* (x' :- y')) refl k x y
    hpsi : 0ℚ ≤ twicePsiQ k (x - y)
    hpsi = subst (λ v → 0ℚ ≤ v) hassoc (mul-nonneg hk (sq-nonneg (x - y)))
    hprod : 0ℚ ≤ t * (1ℚ - t) * twicePsiQ k (x - y)
    hprod = mul-nonneg (mul-nonneg ht0 (sub-nonneg ht1)) hpsi
    hdiff = subst (λ v → 0ℚ ≤ v) (sym hgap) hprod
  in nonneg-sub⇒≤ hdiff

-- 12. laminate_abd.laminate_psi_chord_convex
laminate-psi-chord-convex : ∀ a b d t e1 k1 e2 k2 → 0ℚ ≤ laminateTwicePsiQ a b d (e1 - e2) (k1 - k2) → 0ℚ ≤ t → t ≤ 1ℚ → laminateTwicePsiQ a b d (t * e1 + (1ℚ - t) * e2) (t * k1 + (1ℚ - t) * k2) ≤ t * laminateTwicePsiQ a b d e1 k1 + (1ℚ - t) * laminateTwicePsiQ a b d e2 k2
laminate-psi-chord-convex a b d t e1 k1 e2 k2 hpsd ht0 ht1 =
  let
    hgap
      : t * laminateTwicePsiQ a b d e1 k1 + (1ℚ - t) * laminateTwicePsiQ a b d e2 k2
        - laminateTwicePsiQ a b d (t * e1 + (1ℚ - t) * e2) (t * k1 + (1ℚ - t) * k2)
        ≡ t * (1ℚ - t) * laminateTwicePsiQ a b d (e1 - e2) (k1 - k2)
    hgap = solve 8 (λ a' b' d' t' e1' k1' e2' k2' →
      let
        two = con 1ℚ :+ con 1ℚ
        p1 = a' :* e1' :* e1' :+ two :* b' :* e1' :* k1' :+ d' :* k1' :* k1'
        p2 = a' :* e2' :* e2' :+ two :* b' :* e2' :* k2' :+ d' :* k2' :* k2'
        em = t' :* e1' :+ (con 1ℚ :- t') :* e2'
        km = t' :* k1' :+ (con 1ℚ :- t') :* k2'
        pm = a' :* em :* em :+ two :* b' :* em :* km :+ d' :* km :* km
        ed = e1' :- e2'
        kd = k1' :- k2'
        pd = a' :* ed :* ed :+ two :* b' :* ed :* kd :+ d' :* kd :* kd
      in t' :* p1 :+ (con 1ℚ :- t') :* p2 :- pm := t' :* (con 1ℚ :- t') :* pd) refl a b d t e1 k1 e2 k2
    hprod = mul-nonneg (mul-nonneg ht0 (sub-nonneg ht1)) hpsd
    hdiff = subst (λ v → 0ℚ ≤ v) (sym hgap) hprod
  in nonneg-sub⇒≤ hdiff
