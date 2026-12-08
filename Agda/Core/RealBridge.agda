-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- UMST-Formal: Core/RealBridge.agda
--
-- Twin of Lean/Core/RealBridge.lean and Coq/Core/RealBridge.v over exact
-- rationals: CoreAdmissible <-> SecondLaw transition bridge (importing
-- Core.Gate and Process), jointFreeEnergy cast compatibility, erase-case
-- soundness/refutation from ln 2 enclosures, and measureFeedback transfer.
-- Checked under --safe with zero postulates.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Core.RealBridge where

open import Data.Product using (_×_; _,_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _-_; -_; _≤_; _<_; ∣_∣; nonNegative)
open import Data.Rational.Properties
  using (≤-trans; <-≤-trans; ≤-<-trans; <-irrefl; +-mono-≤; ≤-refl;
         *-monoˡ-≤-nonNeg; nonNeg*nonNeg⇒nonNeg)
open import Data.Rational.Solver using (module +-*-Solver)
open import Function using (_⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

open import Core.Gate using (ThermodynamicSystem; CoreAdmissible)
open import Concrete.Gate using (ThermodynamicState; mkState)
open import Process using (SecondLaw; transition; thermodynamic)

open +-*-Solver

-- Generic cast from any rational ThermodynamicSystem S into Process's ThermodynamicState.
toReal : ∀ {S : Set} (sys : ThermodynamicSystem S) → S → ThermodynamicState
toReal sys s = mkState (ThermodynamicSystem.density sys s) (ThermodynamicSystem.free-energy sys s) 0ℚ 0ℚ

-- Generic bridge between CoreAdmissible on any carrier S and the transition case of SecondLaw.
coreAdmissible-iff-secondLaw-generic : ∀ {S : Set} (sys : ThermodynamicSystem S) (old new : S) →
  CoreAdmissible sys old new ⇔ SecondLaw transition (thermodynamic (toReal sys old) (toReal sys new))
coreAdmissible-iff-secondLaw-generic sys old new = mk⇔
  (λ c → record { mass-conserved = CoreAdmissible.mass-conserved c ; dissipation-nonneg = CoreAdmissible.dissipation-nonneg c })
  (λ s → record { mass-conserved = CoreAdmissible.mass-conserved s ; dissipation-nonneg = CoreAdmissible.dissipation-nonneg s })

-- Any admissible candidate over any carrier S transfers to SecondLaw transition.
cand-secondLaw-generic : ∀ {S : Set} (sys : ThermodynamicSystem S) (old new : S) →
  CoreAdmissible sys old new →
  SecondLaw transition (thermodynamic (toReal sys old) (toReal sys new))
cand-secondLaw-generic sys old new c =
  record { mass-conserved = CoreAdmissible.mass-conserved c ; dissipation-nonneg = CoreAdmissible.dissipation-nonneg c }

-- Joint free energy algebraic compatibility: U - T * S - 1 * T * I = U - T * (S + I).
jointFreeEnergy-toReal : ∀ U T S I →
  U - T * S - 1ℚ * T * I ≡ U - T * (S + I)
jointFreeEnergy-toReal =
  solve 4 (λ u t s i → u :- t :* s :- con 1ℚ :* t :* i := u :- t :* (s :+ i)) refl

-- Rational erase-case soundness: bits * T * ln2-hi <= W certifies bits * T * ln2 <= W.
erase-cert-sound : ∀ T W bits ln2-val ln2-hi →
  0ℚ ≤ T →
  0ℚ ≤ bits →
  ln2-val ≤ ln2-hi →
  (bits * T) * ln2-hi ≤ W →
  (bits * T) * ln2-val ≤ W
erase-cert-sound T W bits ln2-val ln2-hi hT hbits hln hcert =
  ≤-trans
    (*-monoˡ-≤-nonNeg (bits * T) {{nonNeg*nonNeg⇒nonNeg bits {{nonNegative hbits}} T {{nonNegative hT}}}} hln)
    hcert

-- Rational erase-case refutation: W < bits * T * ln2-lo refutes bits * T * ln2 <= W.
erase-cert-refutes : ∀ T W bits ln2-val ln2-lo →
  0ℚ ≤ T →
  0ℚ ≤ bits →
  ln2-lo ≤ ln2-val →
  W < (bits * T) * ln2-lo →
  ¬ ((bits * T) * ln2-val ≤ W)
erase-cert-refutes T W bits ln2-val ln2-lo hT hbits hln href hsl =
  let h1 : (bits * T) * ln2-lo ≤ (bits * T) * ln2-val
      h1 = *-monoˡ-≤-nonNeg (bits * T)
             {{nonNeg*nonNeg⇒nonNeg bits {{nonNegative hbits}} T {{nonNegative hT}}}} hln
  in <-irrefl refl (<-≤-trans href (≤-trans h1 hsl))

-- Rational measureFeedback bridge: I-lo <= I-true transfers the feedback certificate.
feedback-cert-sound : ∀ kBT extWork dF I-lo I-true →
  0ℚ ≤ kBT →
  I-lo ≤ I-true →
  extWork ≤ (- dF) + kBT * I-lo →
  extWork ≤ (- dF) + kBT * I-true
feedback-cert-sound kBT extWork dF I-lo I-true hkBT hI hcert =
  ≤-trans hcert (+-mono-≤ (≤-refl { - dF }) (*-monoˡ-≤-nonNeg kBT {{nonNegative hkBT}} hI))
