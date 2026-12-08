-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- UMST-Formal: FFU/Models.agda — Unit and foundation-model relations (FFU-L1).
--
-- Twin of Lean/FFU/Models.lean, Coq/FFU/Models.v, Haskell/UMST/FFU/Models.hs.
-- Zero unproved obligations.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module FFU.Models where

open import Data.Bool using (true)
open import Data.List using (List; []; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product using (proj₂)
open import Data.Rational using (ℚ; _≤_; _<_)
open import Data.Sum using (inj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

open import Concrete.Gate using (ThermodynamicState)
open import Excitement using (module Select)
open import Origin using (EnvContext)
open import FFU.Unit using
  ( SpineId; sp-forecast; FrugalUnit; unit-state; unit-ctx; unit-consumed; unit-return
  ; AdmissibleUnit; unit-step-descends )

-- ffu.ffu_offline_complete: a unit with an empty priors registry still descends on selection.
ffu-offline-complete : (jointFreeEnergy : ThermodynamicState → ℚ)
  (u : FrugalUnit ThermodynamicState) →
  EnvContext.ctx-priors (unit-ctx u) ≡ [] →
  let open Select jointFreeEnergy (unit-state u) in
  ∀ (cands : List Cand) (c : Cand) →
  select cands ≡ inj₁ c →
  candEnergy c < jointFreeEnergy (unit-state u)
ffu-offline-complete jointFreeEnergy u _ =
  unit-step-descends jointFreeEnergy u

-- ffu.fm_selected_no_worse: selection over fm ++ phys ++ base is no worse than any tagged member.
fm-selected-no-worse : (jointFreeEnergy : ThermodynamicState → ℚ)
  (src : ThermodynamicState) →
  let open Select jointFreeEnergy src in
  ∀ (fmCands physCands baseCands : List Cand) (c : Cand) →
  select (fmCands ++ physCands ++ baseCands) ≡ inj₁ c →
  ∀ {c′} → c′ ∈ (fmCands ++ physCands ++ baseCands) →
  evidenceTagged c′ ≡ true →
  candEnergy c ≤ candEnergy c′
fm-selected-no-worse jointFreeEnergy src fmCands physCands baseCands c hsel =
  proj₂ (proj₂ (Select.select-minimal jointFreeEnergy src (fmCands ++ physCands ++ baseCands) c hsel))

-- ffu.fm_evidence_return: an admissible unit consuming sp-forecast returns non-empty evidence.
fm-evidence-return : {S : Set} (u : FrugalUnit S) →
  sp-forecast ∈ unit-consumed u →
  AdmissibleUnit u →
  unit-return u sp-forecast ≢ []
fm-evidence-return u hin hadm = hadm sp-forecast hin
