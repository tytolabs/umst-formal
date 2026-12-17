-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- FFU.Group (FFU-L2-GROUP-LEAN) — twin of Lean/FFU/Group.lean and
-- Coq/FFU/Group.v. Checked with --safe.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module FFU.Group where

open import Data.List using (List; [])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product using (_×_; _,_; ∃-syntax)
open import Data.Rational as ℚ using (ℚ; 0ℚ; _≤_; _+_; _-_; _*_; _⊓_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (¬_)

open import ConditionalInformation using (mi)
open import FFU.Unit using (SpineId; FrugalUnit; AdmissibleUnit; unit-consumed; unit-return; empty-return-inadmissible)
open import Coordination.CooperationSaving
  using (separateFloor; gluedFloor; savingFloor;
         glued-floor-saving; coordinationSaving-secondLaw)

record UnitGroup (S : Set) : Set where
  constructor mkUnitGroup
  field
    members : List (FrugalUnit S)

groupAdmissible : ∀ {S : Set} → UnitGroup S → Set
groupAdmissible g = ∀ u → u ∈ UnitGroup.members g → AdmissibleUnit u

group-admissible-of-members :
  ∀ {S : Set} (g : UnitGroup S) →
  (groupAdmissible g → ∀ u → u ∈ UnitGroup.members g → AdmissibleUnit u) ×
  ((∀ u → u ∈ UnitGroup.members g → AdmissibleUnit u) → groupAdmissible g)
group-admissible-of-members g = (λ h → h) , (λ h → h)

group-empty-member-inadmissible :
  ∀ {S : Set} (g : UnitGroup S) (u : FrugalUnit S) →
  u ∈ UnitGroup.members g →
  ∃[ s ] (s ∈ unit-consumed u × unit-return u s ≡ []) →
  ¬ groupAdmissible g
group-empty-member-inadmissible g u hu hEmpty hGrp =
  empty-return-inadmissible u hEmpty (hGrp u hu)

group-coordination-saving-from-erase :
  ∀ kBT hA hB hAB →
  0ℚ ≤ kBT →
  0ℚ ≤ mi hA hB hAB →
  mi hA hB hAB ≤ hA →
  mi hA hB hAB ≤ hB →
  (gluedFloor kBT hAB ≡ separateFloor kBT hA hB - savingFloor kBT hA hB hAB) ×
  (0ℚ ≤ savingFloor kBT hA hB hAB) ×
  (savingFloor kBT hA hB hAB ≤ kBT * (hA ⊓ hB))
group-coordination-saving-from-erase = glued-floor-saving

group-coordination-saving-secondLaw :
  ∀ kBT wA wB wAB hA hB hAB →
  kBT * hA ≤ wA →
  kBT * hB ≤ wB →
  kBT * hAB ≤ wAB →
  (0ℚ ≤ wA - kBT * hA) ×
  (0ℚ ≤ wB - kBT * hB) ×
  (wA + wB - wAB ≤ (wA - kBT * hA) + (wB - kBT * hB) + savingFloor kBT hA hB hAB)
group-coordination-saving-secondLaw = coordinationSaving-secondLaw
