-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- AdaptiveFoldInfimalProjectionLaws (FOLD-INFIMAL-PROJECTION-LAWS) —
-- twin of Lean/AdaptiveFoldInfimalProjectionLaws.lean and Coq twin.
-- Checked with --safe.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module AdaptiveFoldInfimalProjectionLaws where

open import Data.Rational as ℚ using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_)
open import Data.Rational.Properties as ℚP using (≤-trans; ≤-antisym)
open import Data.Rational.Solver using (module +-*-Solver)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)

open +-*-Solver

infimal-projection-zero :
  ∀ (phi : ℚ → ℚ → ℚ) (phiBar : ℚ → ℚ) →
  phi 0ℚ 0ℚ ≡ 0ℚ →
  (∀ x → 0ℚ ≤ phiBar x) →
  (∀ x y → phiBar x ≤ phi x y) →
  phiBar 0ℚ ≡ 0ℚ
infimal-projection-zero phi phiBar hZero hNonneg hInf =
  ≤-antisym (subst (phiBar 0ℚ ≤_) hZero (hInf 0ℚ 0ℚ)) (hNonneg 0ℚ)

infimal-projection-convex :
  ∀ (phi : ℚ → ℚ → ℚ) (phiBar : ℚ → ℚ) →
  (∀ x1 y1 x2 y2 t → 0ℚ ≤ t → t ≤ 1ℚ →
    phi ((1ℚ - t) * x1 + t * x2) ((1ℚ - t) * y1 + t * y2) ≤
      (1ℚ - t) * phi x1 y1 + t * phi x2 y2) →
  (∀ x y → phiBar x ≤ phi x y) →
  ∀ x1 y1 x2 y2 t → 0ℚ ≤ t → t ≤ 1ℚ →
  phiBar x1 ≡ phi x1 y1 →
  phiBar x2 ≡ phi x2 y2 →
  phiBar ((1ℚ - t) * x1 + t * x2) ≤ (1ℚ - t) * phiBar x1 + t * phiBar x2
infimal-projection-convex phi phiBar hJC hInf x1 y1 x2 y2 t ht0 ht1 hAtt1 hAtt2 =
  let h1 = hInf ((1ℚ - t) * x1 + t * x2) ((1ℚ - t) * y1 + t * y2)
      h2 = hJC x1 y1 x2 y2 t ht0 ht1
      hR : (1ℚ - t) * phi x1 y1 + t * phi x2 y2 ≡ (1ℚ - t) * phiBar x1 + t * phiBar x2
      hR = trans (cong (λ u → (1ℚ - t) * u + t * phi x2 y2) (sym hAtt1))
                 (cong (λ v → (1ℚ - t) * phiBar x1 + t * v) (sym hAtt2))
  in subst (phiBar ((1ℚ - t) * x1 + t * x2) ≤_) hR (≤-trans h1 h2)

cochain-commutes-hanging-face-flux :
  ∀ rDelta deltaR f1 f2 →
  rDelta ≡ deltaR →
  deltaR ≡ f1 + f2 →
  rDelta ≡ f1 + f2
cochain-commutes-hanging-face-flux _ _ _ _ hComm hFineSum =
  trans hComm hFineSum

non-commuting-restriction-refused :
  ∀ rDelta deltaR →
  ¬ (rDelta - deltaR ≡ 0ℚ) →
  ¬ (rDelta ≡ deltaR)
non-commuting-restriction-refused rDelta deltaR hDefect hEq =
  hDefect (trans (cong (_- deltaR) hEq) (solve 1 (λ x → x :- x := con 0ℚ) refl deltaR))
