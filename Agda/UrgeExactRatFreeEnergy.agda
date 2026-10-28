-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- Twin of Lean/Urge/ExactRatFreeEnergy.lean: the executable joint free energy F and the candidate energy of selection
-- are exact rationals, the global free energy of a candidate is its candidate energy, and the strict-improvement
-- comparison and the argmin of selection read the same exact values. Over the selection of Agda/Excitement.agda; no
-- postulate.

module UrgeExactRatFreeEnergy where

open import Data.Maybe using (Maybe)
open import Data.Product using (_×_; _,_; ∃-syntax)
open import Data.Rational using (ℚ; _+_; _<_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Concrete.Gate using (ThermodynamicState)
import Excitement

-- The carrier of the executable free energy: the exact rationals.
ExecutableFCarrier : Set
ExecutableFCarrier = ℚ

-- The executable joint free energy F of a state.
executableF : (ThermodynamicState → ℚ) → ThermodynamicState → ExecutableFCarrier
executableF jointFreeEnergy s = jointFreeEnergy s

module ExactRat (jointFreeEnergy : ThermodynamicState → ℚ) (src : ThermodynamicState) where

  open Excitement.Select jointFreeEnergy src

  -- The global free energy of a candidate: its target's joint free energy and its ledger total.
  globalFreeEnergyCand : Cand → ℚ
  globalFreeEnergyCand c = jointFreeEnergy (tgt c) + ledger c

  -- The candidate energy as the executable carrier holds it.
  executableCandEnergy : Cand → ExecutableFCarrier
  executableCandEnergy c = candEnergy c

  executableCandEnergy-eq-candEnergy : (c : Cand) → executableCandEnergy c ≡ candEnergy c
  executableCandEnergy-eq-candEnergy c = refl

  executableCandEnergy-eq-globalFreeEnergyCand : (c : Cand) → executableCandEnergy c ≡ globalFreeEnergyCand c
  executableCandEnergy-eq-globalFreeEnergyCand c = refl

  select-strictImprovement-exact-rat :
    (c : Cand) → (candEnergy c < jointFreeEnergy src) ≡ (executableCandEnergy c < executableF jointFreeEnergy src)
  select-strictImprovement-exact-rat c = refl

  pickMin-uses-exact-rat-energy : (acc : Maybe Cand) (c : Cand) → candEnergy c ≡ executableCandEnergy c
  pickMin-uses-exact-rat-energy acc c = refl

-- Every executable free energy is an exact rational equal to the joint free energy it reads.
exactRatFreeEnergyIdentity : Set
exactRatFreeEnergyIdentity =
  (jointFreeEnergy : ThermodynamicState → ℚ) (s : ThermodynamicState) →
    ∃[ q ] (executableF jointFreeEnergy s ≡ q × jointFreeEnergy s ≡ q)

exactRatFreeEnergyIdentityHolds : exactRatFreeEnergyIdentity
exactRatFreeEnergyIdentityHolds F s = F s , refl , refl
