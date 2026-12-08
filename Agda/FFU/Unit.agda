-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- UMST-Formal: FFU/Unit.agda — Frugal Foundation Unit core laws (FFU-L1).
--
-- Twin of Lean/FFU/Unit.lean, Coq/FFU/Unit.v, Haskell/UMST/FFU/Unit.hs.
-- Zero unproved obligations.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module FFU.Unit where

open import Data.Empty using (⊥)
open import Data.List using (List; [])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_; ∃-syntax)
open import Data.Rational as ℚ using (ℚ; _<_; 0ℚ)
open import Data.Sum using (inj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Nullary using (¬_)

open import Concrete.Gate using (ThermodynamicState; Admissible)
open import Core.Gate using (ThermodynamicSystem; CoreAdmissible)
open import Dignity using (dignity-step)
open import Excitement using (module Select)
open import Origin using
  ( EnvContext; Forecast; HasRegisteredOrigin; LicensedToDispatch
  ; lucky-dignity-step-unchanged )

data SpineId : Set where
  sp-formal sp-ucrs sp-urge sp-arcs sp-web sp-semantics
    sp-chem sp-runtime sp-hal sp-meta sp-selector sp-forecast : SpineId

record EvidenceRecord : Set where
  field
    ev-spine  : SpineId
    ev-digest : ℕ

record FrugalUnit (S : Set) : Set where
  field
    unit-state    : S
    unit-ctx      : EnvContext S
    unit-consumed : List SpineId
    unit-return   : SpineId → List EvidenceRecord

open FrugalUnit public

AdmissibleUnit : {S : Set} → FrugalUnit S → Set
AdmissibleUnit u = ∀ s → s ∈ unit-consumed u → unit-return u s ≢ []

-- ffu.unit_step_descends: a selected unit transition strictly lowers global free energy.
unit-step-descends : (jointFreeEnergy : ThermodynamicState → ℚ)
  (u : FrugalUnit ThermodynamicState) →
  let open Select jointFreeEnergy (unit-state u) in
  ∀ (cands : List Cand) (c : Cand) →
  select cands ≡ inj₁ c →
  candEnergy c < jointFreeEnergy (unit-state u)
unit-step-descends jointFreeEnergy u =
  Select.select-descent jointFreeEnergy (unit-state u)

-- ffu.unit_step_admissible: a selected unit transition is admissible.
unit-step-admissible : (jointFreeEnergy : ThermodynamicState → ℚ)
  (u : FrugalUnit ThermodynamicState) →
  let open Select jointFreeEnergy (unit-state u) in
  ∀ (cands : List Cand) (c : Cand) →
  select cands ≡ inj₁ c →
  Admissible (unit-state u) (tgt c)
unit-step-admissible _ _ _ c _ = Select.step c

-- ffu.unit_dispatch_licensed: dispatch licence requires registered origin and CoreAdmissible.
unit-dispatch-licensed : {S : Set} (sys : ThermodynamicSystem S)
  (u : FrugalUnit S) (f : Forecast S) (new : S) →
  LicensedToDispatch sys (unit-ctx u) f (unit-state u) new →
  HasRegisteredOrigin (unit-ctx u) f × CoreAdmissible sys (unit-state u) new
unit-dispatch-licensed _ _ _ _ h = h

-- ffu.unit_lucky_no_dignity: zero device spend with positive claimed MI leaves dignity unchanged.
unit-lucky-no-dignity : (bitEnergy d delta-mi-bits device-j : ℚ) →
  device-j ≡ 0ℚ →
  0ℚ < bitEnergy →
  0ℚ < delta-mi-bits →
  dignity-step bitEnergy d delta-mi-bits device-j ≡ d
unit-lucky-no-dignity = lucky-dignity-step-unchanged

-- ffu.empty_return_inadmissible: empty evidence return for any consumed spine is inadmissible.
empty-return-inadmissible : {S : Set} (u : FrugalUnit S) →
  (∃[ s ] (s ∈ unit-consumed u × unit-return u s ≡ [])) →
  ¬ AdmissibleUnit u
empty-return-inadmissible u (s , hin , hnil) hadm = hadm s hin hnil
