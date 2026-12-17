-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# OPTIONS --safe #-}

-- | SdfExportLaws (FORMAL-SDF-EXPORT-ZERO-SET-BOUND-AND-FORGETFUL-FUNCTOR):
-- Agda (--safe) twin of Lean/SdfExportLaws.lean across laws F1, F2, F4.
module SdfExportLaws where

open import Data.Product using (_×_; _,_)
open import Data.Rational using (ℚ; _+_; _-_; _*_; -_; _≤_; _⊓_; _⊔_; 0ℚ; 1ℚ; NonNegative; nonNegative)
import Data.Rational.Properties as ℚP
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)

-- 1. sdf_export.zero_set_inclusion (with invM = 1/m, m * invM ≡ 1ℚ, 0ℚ ≤ invM)
zero-set-inclusion : ∀ m invM d absF eps → m * invM ≡ 1ℚ → 0ℚ ≤ invM → m * d ≤ absF → absF ≤ eps → d ≤ eps * invM
zero-set-inclusion m invM d absF eps hinv hinv≥0 hgm heps =
  let
    hmd : m * d ≤ eps
    hmd = ℚP.≤-trans hgm heps
    hmul : (m * d) * invM ≤ eps * invM
    hmul = ℚP.*-monoʳ-≤-nonNeg invM ⦃ nonNegative hinv≥0 ⦄ hmd
    rearr : (m * d) * invM ≡ (m * invM) * d
    rearr = solve 3 (λ a b c → (a :* b) :* c := (a :* c) :* b) refl m d invM
    step1 : (m * d) * invM ≡ 1ℚ * d
    step1 = subst (λ v → (m * d) * invM ≡ v * d) hinv rearr
    step2 : (m * d) * invM ≡ d
    step2 = subst (λ v → (m * d) * invM ≡ v) (ℚP.*-identityˡ d) step1
  in subst (λ v → v ≤ eps * invM) step2 hmul

-- 2. sdf_export.zero_set_hausdorff_bound
zero-set-hausdorff-bound : ∀ m m' d1 d2 eps → 0ℚ ≤ d1 → 0ℚ ≤ d2 → m * d1 ≤ eps → m' * d2 ≤ eps → (m ⊓ m') * (d1 ⊔ d2) ≤ eps
zero-set-hausdorff-bound m m' d1 d2 eps hd1 hd2 hb1 hb2 =
  let
    h1 : (m ⊓ m') * d1 ≤ eps
    h1 = ℚP.≤-trans (ℚP.*-monoʳ-≤-nonNeg d1 ⦃ nonNegative hd1 ⦄ (ℚP.p⊓q≤p m m')) hb1
    h2 : (m ⊓ m') * d2 ≤ eps
    h2 = ℚP.≤-trans (ℚP.*-monoʳ-≤-nonNeg d2 ⦃ nonNegative hd2 ⦄ (ℚP.p⊓q≤q m m')) hb2
  in helper d1 d2 (ℚP.≤-total d1 d2) h1 h2
  where
    helper : ∀ a b → (a ≤ b) Data.Sum.⊎ (b ≤ a) → (m ⊓ m') * a ≤ eps → (m ⊓ m') * b ≤ eps → (m ⊓ m') * (a ⊔ b) ≤ eps
    helper a b (inj₁ a≤b) _ hb =
      let eq : a ⊔ b ≡ b
          eq = ℚP.≤-antisym (ℚP.⊔-lub a≤b ℚP.≤-refl) (subst (λ v → b ≤ v) (ℚP.⊔-comm b a) (ℚP.p≤p⊔q b a))
      in subst (λ v → (m ⊓ m') * v ≤ eps) (sym eq) hb
    helper a b (inj₂ b≤a) ha _ =
      let eq : a ⊔ b ≡ a
          eq = ℚP.≤-antisym (ℚP.⊔-lub ℚP.≤-refl b≤a) (ℚP.p≤p⊔q a b)
      in subst (λ v → (m ⊓ m') * v ≤ eps) (sym eq) ha

-- 3. sdf_export.forgetful_zero_erasure
forgetful-zero-erasure : ∀ exported sidecar → (exported + sidecar) - (exported + sidecar) ≡ 0ℚ
forgetful-zero-erasure = solve 2 (λ e s → (e :+ s) :- (e :+ s) := con 0ℚ) refl

-- 4. sdf_export.omitted_bit_count_additive
omitted-bit-count-additive : ∀ cellCollapseBits channelWidthBits → 0ℚ ≤ cellCollapseBits → 0ℚ ≤ channelWidthBits → 0ℚ ≤ cellCollapseBits + channelWidthBits
omitted-bit-count-additive _ _ hc hw = ℚP.+-mono-≤ hc hw

-- 5. sdf_export.rational_grid_lcm_exact (invB1 = 1/b1, invB2 = 1/b2)
rational-grid-lcm-exact : ∀ a1 b1 invB1 a2 b2 invB2 → b1 * invB1 ≡ 1ℚ → b2 * invB2 ≡ 1ℚ → (a1 * invB1 ≡ (a1 * b2) * (invB1 * invB2)) × (a2 * invB2 ≡ (a2 * b1) * (invB1 * invB2))
rational-grid-lcm-exact a1 b1 invB1 a2 b2 invB2 hb1 hb2 =
  let
    e1a : (a1 * b2) * (invB1 * invB2) ≡ (a1 * invB1) * (b2 * invB2)
    e1a = solve 4 (λ x y z w → (x :* y) :* (z :* w) := (x :* z) :* (y :* w)) refl a1 b2 invB1 invB2
    e1b : (a1 * b2) * (invB1 * invB2) ≡ (a1 * invB1) * 1ℚ
    e1b = subst (λ v → (a1 * b2) * (invB1 * invB2) ≡ (a1 * invB1) * v) hb2 e1a
    e1c : (a1 * b2) * (invB1 * invB2) ≡ a1 * invB1
    e1c = subst (λ v → (a1 * b2) * (invB1 * invB2) ≡ v) (ℚP.*-identityʳ (a1 * invB1)) e1b

    e2a : (a2 * b1) * (invB1 * invB2) ≡ (a2 * invB2) * (b1 * invB1)
    e2a = solve 4 (λ x y z w → (x :* y) :* (z :* w) := (x :* w) :* (y :* z)) refl a2 b1 invB1 invB2
    e2b : (a2 * b1) * (invB1 * invB2) ≡ (a2 * invB2) * 1ℚ
    e2b = subst (λ v → (a2 * b1) * (invB1 * invB2) ≡ (a2 * invB2) * v) hb1 e2a
    e2c : (a2 * b1) * (invB1 * invB2) ≡ a2 * invB2
    e2c = subst (λ v → (a2 * b1) * (invB1 * invB2) ≡ v) (ℚP.*-identityʳ (a2 * invB2)) e2b
  in (sym e1c , sym e2c)

-- 6. sdf_export.tolerance_enclosure_monotone
tolerance-enclosure-monotone : ∀ eps' eps invM → 0ℚ ≤ invM → eps' ≤ eps → eps' * invM ≤ eps * invM
tolerance-enclosure-monotone _ _ invM hinv hle =
  ℚP.*-monoʳ-≤-nonNeg invM ⦃ nonNegative hinv ⦄ hle
