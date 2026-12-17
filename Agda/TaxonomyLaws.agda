-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# OPTIONS --safe #-}

module TaxonomyLaws where

open import Data.Rational using (ℚ; _+_; _⊔_; _≤_; 0ℚ)
import Data.Rational.Properties as ℚP
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; subst)

private
  r≤l⊔r : ∀ a b → b ≤ a ⊔ b
  r≤l⊔r a b = subst (λ u → b ≤ u) (ℚP.⊔-comm b a) (ℚP.p≤p⊔q b a)

galois-diam-ball-iff :
  ∀ d1 d2 h →
  ((d1 ⊔ d2 ≤ h) → (d1 ≤ h) × (d2 ≤ h))
  × (((d1 ≤ h) × (d2 ≤ h)) → (d1 ⊔ d2 ≤ h))
galois-diam-ball-iff d1 d2 h =
  (λ hm → ℚP.≤-trans (ℚP.p≤p⊔q d1 d2) hm , ℚP.≤-trans (r≤l⊔r d1 d2) hm) ,
  (λ { (h1 , h2) → ℚP.⊔-lub h1 h2 })

ultrametric-pointwise-max-triangle :
  ∀ u1xy u1yz u1xz u2xy u2yz u2xz →
  u1xz ≤ u1xy ⊔ u1yz → u2xz ≤ u2xy ⊔ u2yz →
  u1xz ⊔ u2xz ≤ (u1xy ⊔ u2xy) ⊔ (u1yz ⊔ u2yz)
ultrametric-pointwise-max-triangle u1xy u1yz u1xz u2xy u2yz u2xz h1 h2 =
  ℚP.⊔-lub
    (ℚP.≤-trans h1 (ℚP.⊔-lub
      (ℚP.≤-trans (ℚP.p≤p⊔q u1xy u2xy) (ℚP.p≤p⊔q (u1xy ⊔ u2xy) (u1yz ⊔ u2yz)))
      (ℚP.≤-trans (ℚP.p≤p⊔q u1yz u2yz) (r≤l⊔r (u1xy ⊔ u2xy) (u1yz ⊔ u2yz)))))
    (ℚP.≤-trans h2 (ℚP.⊔-lub
      (ℚP.≤-trans (r≤l⊔r u1xy u2xy) (ℚP.p≤p⊔q (u1xy ⊔ u2xy) (u1yz ⊔ u2yz)))
      (ℚP.≤-trans (r≤l⊔r u1yz u2yz) (r≤l⊔r (u1xy ⊔ u2xy) (u1yz ⊔ u2yz)))))

rank-fold-coarsening-monotone :
  ∀ m1 m2 → 0ℚ ≤ m1 → 0ℚ ≤ m2 →
  (m1 ≤ m1 + m2) × (m2 ≤ m1 + m2) × (m1 + m2 ≡ m2 + m1)
rank-fold-coarsening-monotone m1 m2 h1 h2 =
  subst (λ u → u ≤ m1 + m2) (ℚP.+-identityʳ m1) (ℚP.+-monoʳ-≤ m1 h2) ,
  subst (λ u → u ≤ m1 + m2) (ℚP.+-identityˡ m2) (ℚP.+-monoˡ-≤ m2 h1) ,
  ℚP.+-comm m1 m2
