-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- Twin of Lean/Urge/CarrierProduct.lean: the repository history carrier is the product of five factors (the UMST
-- history snapshot, the ucrs stamp, the SDF/FRep digest, the exact rational algorithm slot and the invariant
-- witness); its projections round-trip the constructor, a stamp extended along a transition keeps its ucrs sequence,
-- and recovery on a carrier head is the selection of Agda/Excitement.agda. No postulate.

module UrgeCarrierProduct where

open import Data.Bool using (Bool; true; false)
open import Data.List using (List)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ) renaming (_<_ to _<ℕ_)
open import Data.Product using (_×_)
open import Data.Rational using (ℚ; 0ℚ; _≤_)
open import Data.Sum using (_⊎_)
open import Data.Unit using (⊤)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Concrete.Gate using (ThermodynamicState)
import Excitement
open import UrgeAdmitKleisli using (HistorySnapshot; HistoryTransition)
open HistorySnapshot using (commitId)
open HistoryTransition using (prior; post)

-- The ucrs stamp tier: wall only, or wall with a ucrs sequence.
data StampTier : Set where
  wallOnly wallPlusSeq : StampTier

-- A ucrs observation stamp: the wall chronology and the optional ucrs sequence.
record UcrsStamp : Set where
  constructor mkUcrsStamp
  field
    observedAtWall : ℕ
    ucrsSeq        : Maybe ℕ
    tier           : StampTier
open UcrsStamp

wallOnlyStamp : ℕ → UcrsStamp
wallOnlyStamp wall = mkUcrsStamp wall nothing wallOnly

wallPlusSeqStamp : ℕ → ℕ → UcrsStamp
wallPlusSeqStamp wall seq = mkUcrsStamp wall (just seq) wallPlusSeq

-- The SDF canonical digest and the FRep grain.
record SdfFRep : Set where
  constructor mkSdfFRep
  field
    canonicalDigest : ℕ
    frepGrain       : ℕ

-- The exact rational algorithm slot.
record ExactAlg : Set where
  constructor mkExactAlg
  field
    value : ℚ
    opTag : ℕ

-- The invariant witness bundle.
record InvariantWitness : Set₁ where
  constructor mkInvariantWitness
  field
    satisfied   : Bool
    marginH     : ℚ
    witnessProp : Set
open InvariantWitness

satisfiedWitness : InvariantWitness
satisfiedWitness = mkInvariantWitness true 0ℚ ⊤

rejectedWitness : InvariantWitness
rejectedWitness = mkInvariantWitness false 0ℚ ⊥

-- The history carrier: the product of five factors.
record HistoryCarrier : Set₁ where
  constructor mkHistoryCarrier
  field
    umst     : HistorySnapshot
    stamp    : UcrsStamp
    sdfFRep  : SdfFRep
    exactAlg : ExactAlg
    witness  : InvariantWitness
open HistoryCarrier

umstProj : HistoryCarrier → HistorySnapshot
umstProj = umst

stampProj : HistoryCarrier → UcrsStamp
stampProj = stamp

sdfFRepProj : HistoryCarrier → SdfFRep
sdfFRepProj = sdfFRep

exactAlgProj : HistoryCarrier → ExactAlg
exactAlgProj = exactAlg

witnessProj : HistoryCarrier → InvariantWitness
witnessProj = witness

carrierMk : HistorySnapshot → UcrsStamp → SdfFRep → ExactAlg → InvariantWitness → HistoryCarrier
carrierMk = mkHistoryCarrier

carrierMk-umstProj : ∀ h s d a w → umstProj (carrierMk h s d a w) ≡ h
carrierMk-umstProj h s d a w = refl

carrierMk-stampProj : ∀ h s d a w → stampProj (carrierMk h s d a w) ≡ s
carrierMk-stampProj h s d a w = refl

carrierMk-sdfFRepProj : ∀ h s d a w → sdfFRepProj (carrierMk h s d a w) ≡ d
carrierMk-sdfFRepProj h s d a w = refl

carrierMk-exactAlgProj : ∀ h s d a w → exactAlgProj (carrierMk h s d a w) ≡ a
carrierMk-exactAlgProj h s d a w = refl

carrierMk-witnessProj : ∀ h s d a w → witnessProj (carrierMk h s d a w) ≡ w
carrierMk-witnessProj h s d a w = refl

-- A carrier is well formed when its stamp carries a wall time and its witness margin is non-negative.
carrierWellFormed : HistoryCarrier → Set
carrierWellFormed c = (0 <ℕ observedAtWall (stamp c)) × (0ℚ ≤ marginH (witness c))

-- The append-only extension of a stamp along a history transition.
extendStamp : UcrsStamp → ℕ → UcrsStamp
extendStamp prior′ postWall with ucrsSeq prior′
... | nothing  = wallOnlyStamp postWall
... | just seq = wallPlusSeqStamp postWall seq

extendStamp-preserves-seq : ∀ prior′ postWall → ucrsSeq (extendStamp prior′ postWall) ≡ ucrsSeq prior′
extendStamp-preserves-seq prior′ postWall with ucrsSeq prior′
... | nothing  = refl
... | just seq = refl

-- The carrier along a history transition: the post snapshot and the extended stamp.
carrierAlongTransition : (t : HistoryTransition) (c : HistoryCarrier) →
  commitId (umst c) ≡ commitId (prior t) → ℕ → HistoryCarrier
carrierAlongTransition t c _ postWall =
  mkHistoryCarrier (post t) (extendStamp (stamp c) postWall) (sdfFRep c) (exactAlg c) (witness c)

-- Recovery on a carrier head is the selection of Excitement, with no second argmin.
module Recovery (jointFreeEnergy : ThermodynamicState → ℚ) (head : ThermodynamicState) where
  open Excitement.Select jointFreeEnergy head

  carrierSelect : List Cand → Cand ⊎ Excitement.Residue
  carrierSelect = select

  carrierRecovery : List Cand → Cand ⊎ Excitement.Residue
  carrierRecovery = carrierSelect
