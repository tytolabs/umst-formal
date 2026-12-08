-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- UMST-Formal: UrgeSupervision.agda
--
-- Twin of Lean/Urge/Supervision.lean and Coq/UrgeSupervision.v:
-- 5-phase supervision loop and local vs offline transport admissibility.
-- Checked under --safe with zero postulates.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module UrgeSupervision where

open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_; length)
open import Data.Nat using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

data TransportChannel : Set where
  chLocal chGit chMesh chRemote chOffline : TransportChannel

canCarry : TransportChannel → Bool
canCarry chOffline = false
canCarry _         = true

data SupervisionPhase : Set where
  observe reconcile selfHeal verify recordPhase : SupervisionPhase

data SupervisionTier : Set where
  fast slow : SupervisionTier

budgetUs : SupervisionTier → ℕ
budgetUs fast = 100000
budgetUs slow = 1000000

phaseOrder : List SupervisionPhase
phaseOrder = observe ∷ reconcile ∷ selfHeal ∷ verify ∷ recordPhase ∷ []

phaseOrder-len : length phaseOrder ≡ 5
phaseOrder-len = refl

localCycleAdmissible : TransportChannel → Bool
localCycleAdmissible = canCarry

local-admissible : localCycleAdmissible chLocal ≡ true
local-admissible = refl

offline-inadmissible : localCycleAdmissible chOffline ≡ false
offline-inadmissible = refl
