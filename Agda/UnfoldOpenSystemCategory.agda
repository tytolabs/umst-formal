-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- UnfoldOpenSystemCategory (UNFOLD-OPEN-SYSTEM-CATEGORY) — twin of
-- Lean/UnfoldOpenSystemCategory.lean and Coq/UnfoldOpenSystemCategory.v.
-- Checked with --safe.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module UnfoldOpenSystemCategory where

open import Data.Rational as ℚ using (ℚ; 0ℚ; _+_; _-_; _≤_)
open import Data.Rational.Properties as ℚP using (≤-refl; +-mono-≤; +-monoˡ-≤; +-identityʳ)
open import Data.Rational.Solver using (module +-*-Solver)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst; trans)

open +-*-Solver

record OpenStep : Set where
  constructor mkOpenStep
  field
    v0     : ℚ
    v1     : ℚ
    supply : ℚ

open OpenStep public

StepAdmissible : OpenStep → Set
StepAdmissible st = v1 st - v0 st ≤ supply st

idStep : ℚ → OpenStep
idStep v = mkOpenStep v v 0ℚ

seqComp : OpenStep → OpenStep → OpenStep
seqComp st1 st2 = mkOpenStep (v0 st1) (v1 st2) (supply st1 + supply st2)

parComp : OpenStep → OpenStep → OpenStep
parComp st1 st2 = mkOpenStep (v0 st1 + v0 st2) (v1 st1 + v1 st2) (supply st1 + supply st2)

open-id-admissible : ∀ v → StepAdmissible (idStep v)
open-id-admissible v =
  subst (_≤ 0ℚ) (solve 1 (λ x → con 0ℚ := x :- x) refl v) ≤-refl

open-comp-admissible :
  ∀ st1 st2 → v1 st1 ≡ v0 st2 →
  StepAdmissible st1 → StepAdmissible st2 →
  StepAdmissible (seqComp st1 st2)
open-comp-admissible st1 st2 hMatch h1 h2 =
  let hSum = +-mono-≤ h1 h2
      hTel : (v1 st1 - v0 st1) + (v1 st2 - v0 st2) ≡ v1 st2 - v0 st1
      hTel = trans (cong (λ u → (u - v0 st1) + (v1 st2 - v0 st2)) hMatch)
                   (solve 3 (λ a b c → (b :- a) :+ (c :- b) := c :- a) refl (v0 st1) (v0 st2) (v1 st2))
  in subst (_≤ supply st1 + supply st2) hTel hSum

open-parallel-admissible :
  ∀ st1 st2 → StepAdmissible st1 → StepAdmissible st2 →
  StepAdmissible (parComp st1 st2)
open-parallel-admissible st1 st2 h1 h2 =
  let hSum = +-mono-≤ h1 h2
      hEq : (v1 st1 - v0 st1) + (v1 st2 - v0 st2) ≡ (v1 st1 + v1 st2) - (v0 st1 + v0 st2)
      hEq = solve 4 (λ a1 b1 a2 b2 → (b1 :- a1) :+ (b2 :- a2) := (b1 :+ b2) :- (a1 :+ a2))
                  refl (v0 st1) (v1 st1) (v0 st2) (v1 st2)
  in subst (_≤ supply st1 + supply st2) hEq hSum

dirac-interconnection-descent :
  ∀ st1 st2 → StepAdmissible st1 → StepAdmissible st2 →
  supply st1 + supply st2 ≡ 0ℚ →
  v1 (parComp st1 st2) ≤ v0 (parComp st1 st2)
dirac-interconnection-descent st1 st2 h1 h2 hDirac =
  let hPar : (v1 st1 + v1 st2) - (v0 st1 + v0 st2) ≤ 0ℚ
      hPar = subst ((v1 st1 + v1 st2) - (v0 st1 + v0 st2) ≤_) hDirac
                   (open-parallel-admissible st1 st2 h1 h2)
      hAdd = +-monoˡ-≤ (v0 st1 + v0 st2) hPar
      hL : (v1 st1 + v1 st2) - (v0 st1 + v0 st2) + (v0 st1 + v0 st2) ≡ v1 st1 + v1 st2
      hL = solve 2 (λ a b → (b :- a) :+ a := b) refl (v0 st1 + v0 st2) (v1 st1 + v1 st2)
      hR : 0ℚ + (v0 st1 + v0 st2) ≡ v0 st1 + v0 st2
      hR = solve 1 (λ a → con 0ℚ :+ a := a) refl (v0 st1 + v0 st2)
  in subst (λ u → u ≤ v0 st1 + v0 st2) hL
           (subst (λ v → (v1 st1 + v1 st2) - (v0 st1 + v0 st2) + (v0 st1 + v0 st2) ≤ v) hR hAdd)

open-seq-assoc : ∀ a b c → seqComp (seqComp a b) c ≡ seqComp a (seqComp b c)
open-seq-assoc a b c =
  cong (mkOpenStep (v0 a) (v1 c))
       (solve 3 (λ x y z → (x :+ y) :+ z := x :+ (y :+ z)) refl (supply a) (supply b) (supply c))
