-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- Twin of Lean/Urge/ExcitementImport.lean: Urge history recovery is the selection of Agda/Excitement.agda, with no
-- second argmin; recovery and its bare form agree with select, an empty successor list gives the residue
-- noCandidates, and a recovered successor is an admissible step from the prior head. No postulate.

module UrgeExcitementImport where

open import Data.Bool using (Bool; false)
open import Data.List using (List; [])
open import Data.Rational using (ℚ)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Concrete.Gate using (ThermodynamicState; Admissible)
import Excitement
open Excitement using (Residue; noCandidates)

module Recovery (jointFreeEnergy : ThermodynamicState → ℚ) where
  module Sel = Excitement.Select jointFreeEnergy

  -- The context of a history recovery: the prior head and its admissible successor candidates.
  record HistoryRecoveryCtx : Set where
    constructor mkHistoryRecoveryCtx
    field
      prior      : ThermodynamicState
      successors : List (Sel.Cand prior)
  open HistoryRecoveryCtx

  urgeRecovery : (ctx : HistoryRecoveryCtx) → Sel.Cand (prior ctx) ⊎ Residue
  urgeRecovery ctx = Sel.select (prior ctx) (successors ctx)

  urgeRecoverySelect : (p : ThermodynamicState) → List (Sel.Cand p) → Sel.Cand p ⊎ Residue
  urgeRecoverySelect p succs = Sel.select p succs

  urgeRecovery-eq-select : (ctx : HistoryRecoveryCtx) → urgeRecovery ctx ≡ Sel.select (prior ctx) (successors ctx)
  urgeRecovery-eq-select ctx = refl

  urgeRecoverySelect-eq-select : (p : ThermodynamicState) (succs : List (Sel.Cand p)) →
    urgeRecoverySelect p succs ≡ Sel.select p succs
  urgeRecoverySelect-eq-select p succs = refl

  urgeRecovery-eq-urgeRecoverySelect : (ctx : HistoryRecoveryCtx) →
    urgeRecovery ctx ≡ urgeRecoverySelect (prior ctx) (successors ctx)
  urgeRecovery-eq-urgeRecoverySelect ctx = refl

  urgeRecovery-empty : (p : ThermodynamicState) → urgeRecoverySelect p [] ≡ inj₂ noCandidates
  urgeRecovery-empty p = refl

  urgeRecovery-admissible : (p : ThermodynamicState) (succs : List (Sel.Cand p)) (c : Sel.Cand p) →
    urgeRecoverySelect p succs ≡ inj₁ c → Admissible p (Sel.Cand.tgt c)
  urgeRecovery-admissible p succs c _ = Sel.Cand.step c

excitementImportProductionWired : Bool
excitementImportProductionWired = false
