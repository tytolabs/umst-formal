-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- DiscreteNoether (FORMAL-DISCRETE-NOETHER-VARIATIONAL) — twin of
-- Lean/DiscreteNoether.lean and Coq/DiscreteNoether.v. Checked with
-- --safe: Marsden-West discrete Noether conservation, 2D implicit
-- midpoint exact quadratic conservation over ℚ, harmonic oscillator
-- N-step exact conservation, and explicit Euler energy growth.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module DiscreteNoether where

open import Data.Integer as ℤ using (+_; +<+)
open import Data.Nat using (ℕ; zero; suc; z≤n; s≤s)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Rational as ℚ
  using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _-_; -_; _÷_; 1/_; _<_; _≤_; NonZero; *<*; positive)
open import Data.Rational.Properties as ℚP
  using (≤-refl; +-mono-≤; +-monoʳ-<; *-monoˡ-<-pos; *-zeroˡ; *-inverseˡ;
         pos⇒nonZero; +-identityʳ; *-identityʳ)
open import Data.Rational.Solver using (module +-*-Solver)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open +-*-Solver

private
  0<1 : 0ℚ < 1ℚ
  0<1 = *<* (+<+ (s≤s z≤n))

  *-pos : ∀ {x y} → 0ℚ < x → 0ℚ < y → 0ℚ < x * y
  *-pos {x} {y} hx hy = subst (_< x * y) (*-zeroˡ y) (*-monoˡ-<-pos y ⦃ positive hy ⦄ hx)

  two : ℚ
  two = 1ℚ + 1ℚ

  four : ℚ
  four = two + two

  0<two : 0ℚ < two
  0<two = ℚP.+-mono-< 0<1 0<1

  half : ℚ
  half = (1/_ two) ⦃ pos⇒nonZero two ⦃ positive 0<two ⦄ ⦄

discreteMomentum : ℚ → ℚ → ℚ
discreteMomentum d2L deltaQ = d2L * deltaQ

discrete-noether-momentum-conserved :
  ∀ d2Prev d1Curr d2Curr deltaCurr deltaNext →
  d1Curr * deltaCurr + d2Curr * deltaNext ≡ 0ℚ →
  d2Prev + d1Curr ≡ 0ℚ →
  discreteMomentum d2Curr deltaNext ≡ discreteMomentum d2Prev deltaCurr
discrete-noether-momentum-conserved d2Prev d1Curr d2Curr deltaCurr deltaNext hSymm hDEL =
  let h1 : d2Prev * deltaCurr + d1Curr * deltaCurr ≡ 0ℚ
      h1 = trans (sym (solve 3 (λ a b c → (a :+ b) :* c := a :* c :+ b :* c) refl d2Prev d1Curr deltaCurr))
                 (trans (cong (_* deltaCurr) hDEL)
                        (solve 1 (λ c → con 0ℚ :* c := con 0ℚ) refl deltaCurr))
      h2 : d2Curr * deltaNext ≡ (d2Curr * deltaNext + d1Curr * deltaCurr) - d1Curr * deltaCurr
      h2 = solve 2 (λ x y → x := (x :+ y) :- y) refl (d2Curr * deltaNext) (d1Curr * deltaCurr)
      h3 : d2Curr * deltaNext + d1Curr * deltaCurr ≡ 0ℚ
      h3 = trans (solve 2 (λ x y → x :+ y := y :+ x) refl (d2Curr * deltaNext) (d1Curr * deltaCurr)) hSymm
      h4 : d2Prev * deltaCurr ≡ (d2Prev * deltaCurr + d1Curr * deltaCurr) - d1Curr * deltaCurr
      h4 = solve 2 (λ x y → x := (x :+ y) :- y) refl (d2Prev * deltaCurr) (d1Curr * deltaCurr)
  in trans h2 (trans (cong (_- d1Curr * deltaCurr) (trans h3 (sym h1))) (sym h4))

quadHamiltonian2D : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ
quadHamiltonian2D a b c q p = half * (a * q * q + two * b * q * p + c * p * p)

implicit-midpoint-conserves-quadratic :
  ∀ a b c h q0 p0 q1 p1 →
  let qm = half * (q0 + q1)
      pm = half * (p0 + p1)
  in
  q1 - q0 ≡ h * (b * qm + c * pm) →
  p1 - p0 ≡ (- h) * (a * qm + b * pm) →
  quadHamiltonian2D a b c q1 p1 ≡ quadHamiltonian2D a b c q0 p0
implicit-midpoint-conserves-quadratic a b c h q0 p0 q1 p1 hq hp =
  let qm = half * (q0 + q1)
      pm = half * (p0 + p1)
      gq = a * qm + b * pm
      gp = b * qm + c * pm
      hDiff : quadHamiltonian2D a b c q1 p1 - quadHamiltonian2D a b c q0 p0 ≡
              gq * (q1 - q0) + gp * (p1 - p0)
      hDiff = solve 7
        (λ va vb vc vq0 vp0 vq1 vp1 →
          con half :* (va :* vq1 :* vq1 :+ con two :* vb :* vq1 :* vp1 :+ vc :* vp1 :* vp1)
          :- con half :* (va :* vq0 :* vq0 :+ con two :* vb :* vq0 :* vp0 :+ vc :* vp0 :* vp0)
          := (va :* (con half :* (vq0 :+ vq1)) :+ vb :* (con half :* (vp0 :+ vp1))) :* (vq1 :- vq0)
          :+ (vb :* (con half :* (vq0 :+ vq1)) :+ vc :* (con half :* (vp0 :+ vp1))) :* (vp1 :- vp0))
        refl a b c q0 p0 q1 p1
      hZero : gq * (q1 - q0) + gp * (p1 - p0) ≡ 0ℚ
      hZero = trans (cong (λ u → gq * u + gp * (p1 - p0)) hq)
              (trans (cong (λ v → gq * (h * gp) + gp * v) hp)
                     (solve 3 (λ vh vgq vgp → vgq :* (vh :* vgp) :+ vgp :* ((:- vh) :* vgq) := con 0ℚ)
                            refl h gq gp))
      hEq0 : quadHamiltonian2D a b c q1 p1 - quadHamiltonian2D a b c q0 p0 ≡ 0ℚ
      hEq0 = trans hDiff hZero
  in trans (solve 2 (λ x y → x := (x :- y) :+ y) refl (quadHamiltonian2D a b c q1 p1) (quadHamiltonian2D a b c q0 p0))
           (trans (cong (_+ quadHamiltonian2D a b c q0 p0) hEq0)
                  (solve 1 (λ y → con 0ℚ :+ y := y) refl (quadHamiltonian2D a b c q0 p0)))

harmonicEnergy : ℚ → ℚ → ℚ
harmonicEnergy q p = half * (p * p + q * q)

harmonicMidpointStep : (h q p : ℚ) → ⦃ NonZero (four + h * h) ⦄ → ℚ × ℚ
harmonicMidpointStep h q p =
  let d = four + h * h in
  ( ((four - h * h) * q + four * h * p) ÷ d
  , ((four - h * h) * p - four * h * q) ÷ d )

harmonicMidpointIter : (h : ℚ) → ⦃ NonZero (four + h * h) ⦄ → ℕ → ℚ × ℚ → ℚ × ℚ
harmonicMidpointIter _ zero qp = qp
harmonicMidpointIter h (suc k) (q , p) =
  harmonicMidpointIter h k (harmonicMidpointStep h q p)

harmonic-midpoint-step-conserves-energy :
  (h q p : ℚ) → ⦃ nz : NonZero (four + h * h) ⦄ →
  let next = harmonicMidpointStep h q p in
  harmonicEnergy (proj₁ next) (proj₂ next) ≡ harmonicEnergy q p
harmonic-midpoint-step-conserves-energy h q p ⦃ nz ⦄ =
  let d = four + h * h
      invd = (1/_ d) ⦃ nz ⦄
      next = harmonicMidpointStep h q p
      q1 = proj₁ next
      p1 = proj₂ next
      hinv : invd * d ≡ 1ℚ
      hinv = *-inverseˡ d ⦃ nz ⦄
      hq1 : d * q1 ≡ (four - h * h) * q + four * h * p
      hq1 = trans (solve 3 (λ vd vn vi → vd :* (vn :* vi) := vn :* (vi :* vd))
                         refl d ((four - h * h) * q + four * h * p) invd)
                  (trans (cong (((four - h * h) * q + four * h * p) *_) hinv)
                         (*-identityʳ _))
      hp1 : d * p1 ≡ (four - h * h) * p - four * h * q
      hp1 = trans (solve 3 (λ vd vn vi → vd :* (vn :* vi) := vn :* (vi :* vd))
                         refl d ((four - h * h) * p - four * h * q) invd)
                  (trans (cong (((four - h * h) * p - four * h * q) *_) hinv)
                         (*-identityʳ _))
      hScale : d * d * harmonicEnergy q1 p1 ≡ d * d * harmonicEnergy q p
      hScale =
        trans (solve 3 (λ vd vq vp → vd :* vd :* (con half :* (vp :* vp :+ vq :* vq))
                                     := con half :* ((vd :* vp) :* (vd :* vp) :+ (vd :* vq) :* (vd :* vq)))
                       refl d q1 p1)
        (trans (cong (λ u → half * (u * u + (d * q1) * (d * q1))) hp1)
        (trans (cong (λ u → half * (((four - h * h) * p - four * h * q) * ((four - h * h) * p - four * h * q) + u * u)) hq1)
               (solve 3 (λ vh vq vp →
                 con half :* (((con four :- vh :* vh) :* vp :- con four :* vh :* vq)
                              :* ((con four :- vh :* vh) :* vp :- con four :* vh :* vq)
                           :+ ((con four :- vh :* vh) :* vq :+ con four :* vh :* vp)
                              :* ((con four :- vh :* vh) :* vq :+ con four :* vh :* vp))
                 := (con four :+ vh :* vh) :* (con four :+ vh :* vh) :* (con half :* (vp :* vp :+ vq :* vq)))
                 refl h q p)))
      hCancel : ∀ a b → d * d * a ≡ d * d * b → a ≡ b
      hCancel a b eq =
        trans (sym (trans (solve 3 (λ vd vi va → (vi :* vi) :* (vd :* vd :* va) := (vi :* vd) :* (vi :* vd) :* va)
                                 refl d invd a)
                          (trans (cong (λ u → u * u * a) hinv)
                                 (solve 1 (λ va → con 1ℚ :* con 1ℚ :* va := va) refl a))))
        (trans (cong ((invd * invd) *_) eq)
               (trans (solve 3 (λ vd vi vb → (vi :* vi) :* (vd :* vd :* vb) := (vi :* vd) :* (vi :* vd) :* vb)
                             refl d invd b)
                      (trans (cong (λ u → u * u * b) hinv)
                             (solve 1 (λ vb → con 1ℚ :* con 1ℚ :* vb := vb) refl b))))
  in hCancel (harmonicEnergy q1 p1) (harmonicEnergy q p) hScale

harmonic-midpoint-n-steps-conserves-energy :
  (h : ℚ) → ⦃ nz : NonZero (four + h * h) ⦄ → (n : ℕ) → (q p : ℚ) →
  let final = harmonicMidpointIter h n (q , p) in
  harmonicEnergy (proj₁ final) (proj₂ final) ≡ harmonicEnergy q p
harmonic-midpoint-n-steps-conserves-energy h zero q p = refl
harmonic-midpoint-n-steps-conserves-energy h (suc k) q p =
  let next = harmonicMidpointStep h q p in
  trans (harmonic-midpoint-n-steps-conserves-energy h k (proj₁ next) (proj₂ next))
        (harmonic-midpoint-step-conserves-energy h q p)

harmonicEulerStep : ℚ → ℚ → ℚ → ℚ × ℚ
harmonicEulerStep h q p = (q + h * p , p - h * q)

explicit-euler-grows-harmonic-energy :
  ∀ h q p → 0ℚ < h * h → 0ℚ < harmonicEnergy q p →
  let next = harmonicEulerStep h q p in
  harmonicEnergy q p < harmonicEnergy (proj₁ next) (proj₂ next)
explicit-euler-grows-harmonic-energy h q p hh2 hPos =
  let E = harmonicEnergy q p
      next = harmonicEulerStep h q p
      hIdent : harmonicEnergy (proj₁ next) (proj₂ next) ≡ E + (h * h) * E
      hIdent = solve 3 (λ vh vq vp →
        con half :* ((vp :- vh :* vq) :* (vp :- vh :* vq) :+ (vq :+ vh :* vp) :* (vq :+ vh :* vp))
        := con half :* (vp :* vp :+ vq :* vq) :+ (vh :* vh) :* (con half :* (vp :* vp :+ vq :* vq)))
        refl h q p
      hProd : 0ℚ < (h * h) * E
      hProd = *-pos hh2 hPos
      hLt : E + 0ℚ < E + (h * h) * E
      hLt = +-monoʳ-< E hProd
  in subst (λ lhs → lhs < harmonicEnergy (proj₁ next) (proj₂ next)) (+-identityʳ E)
           (subst (λ rhs → E + 0ℚ < rhs) (sym hIdent) hLt)
