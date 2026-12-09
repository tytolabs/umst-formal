-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- ShapeAdmissibleRegion (FORMAL-SHAPE-ADMISSIBLE-REGION):
-- Exact rational Agda twin of Lean/ShapeAdmissibleRegion.lean,
-- Coq/ShapeAdmissibleRegion.v, and Haskell/UMST/ShapeAdmissibleRegion.hs.
-- Checked with --safe.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module ShapeAdmissibleRegion where

open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; -_; _≤_; _+_; _-_; _≤?_)
open import Data.Rational.Properties using
  ( ≤-refl; ≤-trans; <⇒≤; ≰⇒>; +-monoˡ-≤ )
open import Data.Rational.Solver using (module +-*-Solver)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; subst₂)
open import Relation.Nullary using (yes; no)

open import Concrete.Gate using (ThermodynamicState)
open import Convex.PassiveRoute using (MassBall; passive-inequality-secondLaw)
open import Process using (SecondLaw; transition; thermodynamic)

open ThermodynamicState using (free-energy)
open +-*-Solver

secondLawResidual : ℚ → ℚ → ℚ → ℚ
secondLawResidual dF wIn kBTI = dF - wIn - kBTI

InFRepSolid : ℚ → Set
InFRepSolid r = r ≤ 0ℚ

frepIntersect : ℚ → ℚ → ℚ
frepIntersect r1 r2 with r1 ≤? r2
... | yes _ = r2
... | no  _ = r1

frepUnion : ℚ → ℚ → ℚ
frepUnion r1 r2 with r1 ≤? r2
... | yes _ = r1
... | no  _ = r2

-- 1. `shape.residual_sublevel_admissible`
residual-sublevel-admissible :
  ∀ (dF wIn kBTI : ℚ) →
  (InFRepSolid (secondLawResidual dF wIn kBTI) → dF ≤ wIn + kBTI) ×
  (dF ≤ wIn + kBTI → InFRepSolid (secondLawResidual dF wIn kBTI))
residual-sublevel-admissible dF wIn kBTI = fwd , bwd
  where
    fwd : (dF - wIn - kBTI) ≤ 0ℚ → dF ≤ wIn + kBTI
    fwd h =
      subst₂ _≤_
        (solve 3 (λ a b c → ((a :- b) :- c) :+ (b :+ c) := a) refl dF wIn kBTI)
        (solve 2 (λ b c → con 0ℚ :+ (b :+ c) := b :+ c) refl wIn kBTI)
        (+-monoˡ-≤ (wIn + kBTI) h)

    bwd : dF ≤ wIn + kBTI → (dF - wIn - kBTI) ≤ 0ℚ
    bwd h =
      subst₂ _≤_
        (solve 3 (λ a b c → a :+ (con 0ℚ :- (b :+ c)) := (a :- b) :- c) refl dF wIn kBTI)
        (solve 2 (λ b c → (b :+ c) :+ (con 0ℚ :- (b :+ c)) := con 0ℚ) refl wIn kBTI)
        (+-monoˡ-≤ (0ℚ - (wIn + kBTI)) h)

passive-residual-secondLaw :
  ∀ {old new : ThermodynamicState} →
  MassBall old new →
  InFRepSolid (secondLawResidual (free-energy new - free-energy old) 0ℚ 0ℚ) →
  SecondLaw transition (thermodynamic old new)
passive-residual-secondLaw {old} {new} hmass hr =
  let hbal : (free-energy new - free-energy old) + 0ℚ ≤ 0ℚ
      hbal = subst (_≤ 0ℚ)
                   (solve 1 (λ x → (x :- con 0ℚ) :- con 0ℚ := x :+ con 0ℚ) refl (free-energy new - free-energy old))
                   hr
  in passive-inequality-secondLaw hmass ≤-refl hbal

-- 2. `shape.frep_intersect_iff_conjunction`
frep-intersect-iff-conjunction :
  ∀ (r1 r2 : ℚ) →
  (InFRepSolid (frepIntersect r1 r2) → InFRepSolid r1 × InFRepSolid r2) ×
  (InFRepSolid r1 × InFRepSolid r2 → InFRepSolid (frepIntersect r1 r2))
frep-intersect-iff-conjunction r1 r2 with r1 ≤? r2
... | yes r1≤r2 = (λ h → ≤-trans r1≤r2 h , h) , proj₂
... | no  r1≰r2 = (λ h → h , ≤-trans (<⇒≤ (≰⇒> r1≰r2)) h) , proj₁

-- 3. `shape.frep_union_iff_disjunction`
frep-union-iff-disjunction :
  ∀ (r1 r2 : ℚ) →
  (InFRepSolid (frepUnion r1 r2) → InFRepSolid r1 ⊎ InFRepSolid r2) ×
  (InFRepSolid r1 ⊎ InFRepSolid r2 → InFRepSolid (frepUnion r1 r2))
frep-union-iff-disjunction r1 r2 with r1 ≤? r2
... | yes r1≤r2 = inj₁ , (λ { (inj₁ h1) → h1 ; (inj₂ h2) → ≤-trans r1≤r2 h2 })
... | no  r1≰r2 = inj₂ , (λ { (inj₁ h1) → ≤-trans (<⇒≤ (≰⇒> r1≰r2)) h1 ; (inj₂ h2) → h2 })

record SignedDistance (X : Set) : Set₁ where
  constructor mkSignedDistance
  field
    sdDist     : X → X → ℚ
    sdSdf      : X → ℚ
    sdBoundary : X → Set
    sdLipLo    : ∀ x y → sdSdf y - sdSdf x ≤ sdDist x y
    sdLipHi    : ∀ x y → sdSdf x - sdSdf y ≤ sdDist x y
    sdZeroIff  : ∀ x → (sdSdf x ≡ 0ℚ → sdBoundary x) × (sdBoundary x → sdSdf x ≡ 0ℚ)

open SignedDistance public

-- 4. `shape.sdf_lipschitz_and_boundary`
sdf-lipschitz-and-boundary :
  ∀ {X : Set} (S : SignedDistance X) (x y : X) →
  (sdSdf S y - sdSdf S x ≤ sdDist S x y) ×
  (sdSdf S x - sdSdf S y ≤ sdDist S x y) ×
  ((sdSdf S x ≡ 0ℚ → sdBoundary S x) × (sdBoundary S x → sdSdf S x ≡ 0ℚ)) ×
  (sdSdf S x + sdDist S x y ≤ 0ℚ → InFRepSolid (sdSdf S y))
sdf-lipschitz-and-boundary S x y =
  sdLipLo S x y , sdLipHi S x y , sdZeroIff S x , step
  where
    step : sdSdf S x + sdDist S x y ≤ 0ℚ → sdSdf S y ≤ 0ℚ
    step hstep =
      let h1 : sdSdf S y ≤ sdSdf S x + sdDist S x y
          h1 = subst₂ _≤_
                 (solve 2 (λ sx sy → (sy :- sx) :+ sx := sy) refl (sdSdf S x) (sdSdf S y))
                 (solve 2 (λ sx d → d :+ sx := sx :+ d) refl (sdSdf S x) (sdDist S x y))
                 (+-monoˡ-≤ (sdSdf S x) (sdLipLo S x y))
      in ≤-trans h1 hstep
