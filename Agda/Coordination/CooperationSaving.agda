-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- UMST-Formal: Coordination/CooperationSaving.agda
--
-- Twin of Lean/Coordination/CooperationSaving.lean and
-- Coq/Coordination/CooperationSaving.v over exact rationals:
-- cooperation saving derived from the erase case of SecondLaw.
-- Checked under --safe with zero postulates.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Coordination.CooperationSaving where

open import Data.Product using (_×_; _,_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _-_; _≤_; _<_; _⊓_; positive; nonNegative)
open import Data.Rational.Properties
  using (≤-refl; +-mono-≤; +-monoˡ-<; neg-antimono-≤; *-monoˡ-≤-nonNeg; *-monoʳ-<-pos;
         *-cancelˡ-<-nonNeg; <⇒≤; ⊓-glb; *-zeroʳ)
open import Data.Rational.Solver using (module +-*-Solver)
open import Function using (_⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂)

open import ConditionalInformation using (mi)
open +-*-Solver

separateFloor : ℚ → ℚ → ℚ → ℚ
separateFloor kBT hA hB = kBT * (hA + hB)

gluedFloor : ℚ → ℚ → ℚ
gluedFloor kBT hAB = kBT * hAB

savingFloor : ℚ → ℚ → ℚ → ℚ → ℚ
savingFloor kBT hA hB hAB = kBT * mi hA hB hAB

-- Classical subadditivity from I(A; B) >= 0: H(A, B) <= H(A) + H(B).
joint-erasure-sub-additive : ∀ hA hB hAB → 0ℚ ≤ mi hA hB hAB → hAB ≤ hA + hB
joint-erasure-sub-additive hA hB hAB hmi =
  subst₂ _≤_
    (solve 1 (λ x → con 0ℚ :+ x := x) refl hAB)
    (solve 3 (λ a b ab → (a :+ b :- ab) :+ ab := a :+ b) refl hA hB hAB)
    (+-mono-≤ hmi ≤-refl)

-- Symmetric upper bound: H(A) <= H(A, B) gives I(A; B) <= H(B).
mutualInformation-le-entropyY : ∀ hA hB hAB → hA ≤ hAB → mi hA hB hAB ≤ hB
mutualInformation-le-entropyY hA hB hAB h =
  subst₂ _≤_
    (solve 3 (λ a b ab → (a :+ b) :- ab := a :+ b :- ab) refl hA hB hAB)
    (solve 2 (λ b ab → (ab :+ b) :- ab := b) refl hB hAB)
    (+-mono-≤ (+-mono-≤ h ≤-refl) ≤-refl)

-- Positive saving iff shared information: for 0 < kBT, 0 < savingFloor <=> 0 < mi.
savingFloor-pos-iff : ∀ kBT hA hB hAB →
  0ℚ < kBT →
  (0ℚ < savingFloor kBT hA hB hAB) ⇔ (0ℚ < mi hA hB hAB)
savingFloor-pos-iff kBT hA hB hAB hkT = mk⇔ forward backward
  where
  forward : 0ℚ < savingFloor kBT hA hB hAB → 0ℚ < mi hA hB hAB
  forward h =
    *-cancelˡ-<-nonNeg kBT {{nonNegative (<⇒≤ hkT)}} (subst (_< savingFloor kBT hA hB hAB) (sym (*-zeroʳ kBT)) h)

  backward : 0ℚ < mi hA hB hAB → 0ℚ < savingFloor kBT hA hB hAB
  backward h =
    subst (_< savingFloor kBT hA hB hAB) (*-zeroʳ kBT) (*-monoʳ-<-pos kBT {{positive hkT}} h)

-- Glued floor saving: gluedFloor = separateFloor - savingFloor and saving in [0, kBT * min(hA, hB)].
glued-floor-saving : ∀ kBT hA hB hAB →
  0ℚ ≤ kBT →
  0ℚ ≤ mi hA hB hAB →
  mi hA hB hAB ≤ hA →
  mi hA hB hAB ≤ hB →
  (gluedFloor kBT hAB ≡ separateFloor kBT hA hB - savingFloor kBT hA hB hAB) ×
  (0ℚ ≤ savingFloor kBT hA hB hAB) ×
  (savingFloor kBT hA hB hAB ≤ kBT * (hA ⊓ hB))
glued-floor-saving kBT hA hB hAB hkT hmi hleA hleB =
  eq-part , nonneg-part , upper-part
  where
  eq-part : gluedFloor kBT hAB ≡ separateFloor kBT hA hB - savingFloor kBT hA hB hAB
  eq-part =
    solve 4 (λ k a b ab → k :* ab := k :* (a :+ b) :- k :* (a :+ b :- ab))
      refl kBT hA hB hAB

  nonneg-part : 0ℚ ≤ savingFloor kBT hA hB hAB
  nonneg-part =
    subst (_≤ savingFloor kBT hA hB hAB) (*-zeroʳ kBT)
      (*-monoˡ-≤-nonNeg kBT {{nonNegative hkT}} hmi)

  upper-part : savingFloor kBT hA hB hAB ≤ kBT * (hA ⊓ hB)
  upper-part = *-monoˡ-≤-nonNeg kBT {{nonNegative hkT}} (⊓-glb hleA hleB)

-- Joint erasure second law: erasing the joint record dissipates at least gluedFloor.
joint-erasure-secondLaw : ∀ kBT wAB hAB →
  kBT * hAB ≤ wAB →
  gluedFloor kBT hAB ≤ wAB
joint-erasure-secondLaw _ _ _ h = h

-- Coordination saving from the erase case: no group saves more than shared info + separate excesses.
coordinationSaving-secondLaw : ∀ kBT wA wB wAB hA hB hAB →
  kBT * hA ≤ wA →
  kBT * hB ≤ wB →
  kBT * hAB ≤ wAB →
  (0ℚ ≤ wA - kBT * hA) ×
  (0ℚ ≤ wB - kBT * hB) ×
  (wA + wB - wAB ≤ (wA - kBT * hA) + (wB - kBT * hB) + savingFloor kBT hA hB hAB)
coordinationSaving-secondLaw kBT wA wB wAB hA hB hAB hA-sl hB-sl hAB-sl =
  exA , exB , bound
  where
  exA : 0ℚ ≤ wA - kBT * hA
  exA =
    subst (_≤ wA - kBT * hA)
      (solve 1 (λ x → x :- x := con 0ℚ) refl (kBT * hA))
      (+-mono-≤ hA-sl ≤-refl)

  exB : 0ℚ ≤ wB - kBT * hB
  exB =
    subst (_≤ wB - kBT * hB)
      (solve 1 (λ x → x :- x := con 0ℚ) refl (kBT * hB))
      (+-mono-≤ hB-sl ≤-refl)

  bound : wA + wB - wAB ≤ (wA - kBT * hA) + (wB - kBT * hB) + savingFloor kBT hA hB hAB
  bound =
    subst₂ _≤_
      (solve 3 (λ a b ab → (a :+ b) :- ab := a :+ b :- ab) refl wA wB wAB)
      (solve 6 (λ k a b ha hb hab →
        (a :+ b) :- (k :* hab) := (a :- k :* ha) :+ (b :- k :* hb) :+ k :* (ha :+ hb :- hab))
        refl kBT wA wB hA hB hAB)
      (+-mono-≤ (≤-refl {wA + wB}) (neg-antimono-≤ hAB-sl))

netCooperationSaving : ℚ → ℚ → ℚ → ℚ → ℚ
netCooperationSaving e uses sharedBits exchangedBits =
  uses * (sharedBits * e) - exchangedBits * e

-- Amortised cooperation: net saving = e * (uses * I - b), positive iff b < uses * I,
-- and non-positive on a single use whenever I <= b.
cooperation-amortised : ∀ e uses sharedBits exchangedBits →
  0ℚ < e →
  (netCooperationSaving e uses sharedBits exchangedBits ≡ e * (uses * sharedBits - exchangedBits)) ×
  ((0ℚ < netCooperationSaving e uses sharedBits exchangedBits) ⇔ (exchangedBits < uses * sharedBits)) ×
  (uses ≡ 1ℚ → sharedBits ≤ exchangedBits →
    netCooperationSaving e uses sharedBits exchangedBits ≤ 0ℚ)
cooperation-amortised e uses sharedBits exchangedBits he =
  eq-part , iff-part , single-part
  where
  eq-part : netCooperationSaving e uses sharedBits exchangedBits ≡
            e * (uses * sharedBits - exchangedBits)
  eq-part =
    solve 4 (λ e' n i b → n :* (i :* e') :- b :* e' := e' :* (n :* i :- b))
      refl e uses sharedBits exchangedBits

  diff-pos-to-lt : 0ℚ < uses * sharedBits - exchangedBits → exchangedBits < uses * sharedBits
  diff-pos-to-lt h =
    subst₂ _<_
      (solve 1 (λ b → con 0ℚ :+ b := b) refl exchangedBits)
      (solve 2 (λ ni b → (ni :- b) :+ b := ni) refl (uses * sharedBits) exchangedBits)
      (+-monoˡ-< exchangedBits h)

  lt-to-diff-pos : exchangedBits < uses * sharedBits → 0ℚ < uses * sharedBits - exchangedBits
  lt-to-diff-pos h =
    subst₂ _<_
      (solve 1 (λ b → b :- b := con 0ℚ) refl exchangedBits)
      (solve 2 (λ ni b → ni :- b := ni :- b) refl (uses * sharedBits) exchangedBits)
      (+-monoˡ-< (Data.Rational.- exchangedBits) h)

  iff-part : (0ℚ < netCooperationSaving e uses sharedBits exchangedBits) ⇔
             (exchangedBits < uses * sharedBits)
  iff-part = mk⇔ forward backward
    where
    forward : 0ℚ < netCooperationSaving e uses sharedBits exchangedBits → exchangedBits < uses * sharedBits
    forward h =
      let h1 : e * 0ℚ < e * (uses * sharedBits - exchangedBits)
          h1 = subst₂ _<_ (sym (*-zeroʳ e)) eq-part h
      in diff-pos-to-lt (*-cancelˡ-<-nonNeg e {{nonNegative (<⇒≤ he)}} h1)

    backward : exchangedBits < uses * sharedBits → 0ℚ < netCooperationSaving e uses sharedBits exchangedBits
    backward h =
      let h1 : e * 0ℚ < e * (uses * sharedBits - exchangedBits)
          h1 = *-monoʳ-<-pos e {{positive he}} (lt-to-diff-pos h)
      in subst₂ _<_ (*-zeroʳ e) (sym eq-part) h1

  single-part : uses ≡ 1ℚ → sharedBits ≤ exchangedBits →
                netCooperationSaving e uses sharedBits exchangedBits ≤ 0ℚ
  single-part refl hle =
    let hdiff : 1ℚ * sharedBits - exchangedBits ≤ 0ℚ
        hdiff = subst₂ _≤_
          (solve 2 (λ i b → i :- b := con 1ℚ :* i :- b) refl sharedBits exchangedBits)
          (solve 1 (λ b → b :- b := con 0ℚ) refl exchangedBits)
          (+-mono-≤ hle ≤-refl)
    in subst₂ _≤_ (sym eq-part) (*-zeroʳ e)
         (*-monoˡ-≤-nonNeg e {{nonNegative (<⇒≤ he)}} hdiff)
