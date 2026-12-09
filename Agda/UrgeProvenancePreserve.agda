-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: MIT
------------------------------------------------------------------------
-- UMST-Formal: UrgeProvenancePreserve.agda
--
-- Twin of Lean/Urge/ProvenancePreserve.lean and Coq/UrgeProvenancePreserve.v. Provenance is a stamp chain, an
-- admitted DAG commit and a Landauer witness. The witness is a typed value, never ⊤: genesis (no move yet, carrying
-- no proposition) or moved t h, a move t with the proof h that its erasure is an instance of the erase case of the
-- one predicate SecondLaw. A move preserves provenance when the post chain extends the prior chain by the prior
-- commit, the DAG endpoints align with the move and the post witness is the move's witness. An admissible move from
-- the prior commit preserves provenance, its second-law proof being the witness.
--
-- A witness that records a move prices it. Agda carries entropies as rationals (UrgeAdmitKleisli.agda): the erased
-- entropy is at most the entropy the work dissipates (the Clausius bound); for an erasure at bath T with work W,
-- T · H ≤ W (Process.landauerBound); and when the erased entropy is the information l of one bit, with
-- l ≥ ln2Lower (ln 2 a parameter, as in UnfoldTermination.agda), k_B T l ≤ k_B T · W/T (CostOfInformation's
-- bitErasure-cost) and k_B T ln2Lower ≤ k_B T · W/T (UnfoldTermination's erase-spend-ge-enclosure).
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module UrgeProvenancePreserve where

open import Data.List using (List; []; _∷_; _++_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _*_; _-_; Positive; nonNegative)
open import Data.Rational.Properties using (≤-refl; ≤-reflexive; ≤-trans; _≤?_)
open import Data.Rational.Solver using (module +-*-Solver)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; subst)
open import Relation.Nullary.Decidable using (from-yes)

open import Process using (ErasureProcess; SecondLaw; erase; erasure; atBath; landauerBound; erasure-is-transformation)
open import CostOfInformation using (bitErasure-cost)
open import UnfoldTermination using (ln2Lower; erase-spend-ge-enclosure)
open import UrgeAdmitKleisli

open HistoryTransition using (erasureProcess; erasedEntropy)

-- The Landauer witness: genesis (no move yet, carrying no proposition) or moved t h, the move t with the proof h that
-- it is admissible under the erase case of the one second law.
data LandauerWitness : Set where
  genesis : LandauerWitness
  moved   : (t : HistoryTransition) → AdmissibleHistoryTransition t → LandauerWitness

-- The move a witness records: none at genesis.
witnessMove : LandauerWitness → Maybe HistoryTransition
witnessMove genesis     = nothing
witnessMove (moved t _) = just t

-- Typed provenance: stamp chain, admitted DAG commit and Landauer witness.
record Provenance : Set where
  field
    ucrsChain       : List ℕ
    dagCommit       : ℕ
    landauerWitness : LandauerWitness

open Provenance

-- Empty provenance at a genesis commit: no stamps, no move witnessed.
genesisProvenance : ℕ → Provenance
genesisProvenance c = record { ucrsChain = [] ; dagCommit = c ; landauerWitness = genesis }

-- Preservation: the post extends the stamp chain, aligns the DAG endpoints and carries the move's witness.
Preserves : HistoryTransition → Provenance → Provenance → Set
Preserves t prior post =
  dagCommit prior ≡ HistorySnapshot.commitId (HistoryTransition.prior t) ×
  dagCommit post ≡ HistorySnapshot.commitId (HistoryTransition.post t) ×
  ucrsChain post ≡ ucrsChain prior ++ (dagCommit prior ∷ []) ×
  Σ (AdmissibleHistoryTransition t) (λ hSL → landauerWitness post ≡ moved t hSL)

preserves-chain-append : ∀ t prior post → Preserves t prior post →
  ucrsChain post ≡ ucrsChain prior ++ (dagCommit prior ∷ [])
preserves-chain-append t prior post h = proj₁ (proj₂ (proj₂ h))

-- A move that preserves provenance leaves a held witness: the moved witness of that move.
preserves-witness-retained : ∀ t prior post → Preserves t prior post →
  Σ (AdmissibleHistoryTransition t) (λ hSL → landauerWitness post ≡ moved t hSL)
preserves-witness-retained t prior post h = proj₂ (proj₂ (proj₂ h))

-- The witness is the second law: a witness that records a move carries that move's erase instance.
witness-is-second-law : ∀ w t → witnessMove w ≡ just t →
  SecondLaw (erase (erasureProcess t)) (erasure (erasedEntropy t - diracEntropy))
witness-is-second-law genesis      t ()
witness-is-second-law (moved t' h) .t' refl = h

private
  open +-*-Solver
  minus-zero : ∀ a → a - 0ℚ ≡ a
  minus-zero = solve 1 (λ a → a :- con 0ℚ := a) refl
  one-minus : ∀ a → 1ℚ * a - 0ℚ ≡ (a - 0ℚ) - 0ℚ
  one-minus = solve 1 (λ a → con 1ℚ :* a :- con 0ℚ := (a :- con 0ℚ) :- con 0ℚ) refl
  one-mul : ∀ a → a ≡ 1ℚ * a
  one-mul = solve 1 (λ a → a := con 1ℚ :* a) refl

-- The witness prices the erasure: the erased entropy is at most the dissipated entropy W / T; for an erasure at bath
-- T with work W, T · H ≤ W; and when the erased entropy is the information l ≥ ln2Lower of one bit, k_B T l and
-- k_B T ln2Lower are at most k_B T · W / T.
witness-prices-erasure : ∀ w t → witnessMove w ≡ just t →
  (erasedEntropy t ≤ ErasureProcess.dissipatedEntropy (erasureProcess t)) ×
  (∀ T .{{_ : Positive T}} W → erasureProcess t ≡ atBath T W → T * erasedEntropy t ≤ W) ×
  (∀ kT l → 0ℚ ≤ kT → erasedEntropy t ≡ l → ln2Lower ≤ l →
    (kT * l ≤ kT * ErasureProcess.dissipatedEntropy (erasureProcess t)) ×
    (kT * ln2Lower ≤ kT * ErasureProcess.dissipatedEntropy (erasureProcess t)))
witness-prices-erasure w t hw = clausius , landauer , bit
  where
  e = erasureProcess t
  H = erasedEntropy t
  D = ErasureProcess.dissipatedEntropy e
  hSL : AdmissibleHistoryTransition t
  hSL = witness-is-second-law w t hw

  clausius : H ≤ D
  clausius = Equivalence.to (admissible-history-transition-iff t) hSL

  landauer : ∀ T .{{_ : Positive T}} W → e ≡ atBath T W → T * H ≤ W
  landauer T W eq =
    ≤-trans (≤-reflexive (cong (T *_) (sym (minus-zero H))))
      (landauerBound T W (H - diracEntropy) (subst (λ x → SecondLaw (erase x) (erasure (H - diracEntropy))) eq hSL))

  bit : ∀ kT l → 0ℚ ≤ kT → H ≡ l → ln2Lower ≤ l → (kT * l ≤ kT * D) × (kT * ln2Lower ≤ kT * D)
  bit kT .H hk refl hl = si , enc
    where
    hs : 1ℚ * H - 0ℚ ≤ D
    hs = ≤-trans (≤-reflexive (one-minus H)) (erasure-is-transformation e (H - diracEntropy) hSL)
    cost : 1ℚ * (kT * H) ≤ kT * D
    cost = bitErasure-cost kT {{nonNegative hk}} H 1ℚ e hs
    si : kT * H ≤ kT * D
    si = ≤-trans (≤-reflexive (one-mul (kT * H))) cost
    enc : kT * ln2Lower ≤ kT * D
    enc = ≤-trans (≤-reflexive (one-mul (kT * ln2Lower)))
      (erase-spend-ge-enclosure kT H (kT * D) 1ℚ 1ℚ hk (from-yes (0ℚ ≤? ln2Lower)) (from-yes (0ℚ ≤? 1ℚ)) hl ≤-refl
        cost)

-- The provenance after an admitted move: the stamp chain extended by the prior commit, the DAG at the move's target,
-- and the move's witness, built only from the move's second-law proof.
postProvenance : (t : HistoryTransition) → Provenance → AdmissibleHistoryTransition t → Provenance
postProvenance t prior hSL = record
  { ucrsChain = ucrsChain prior ++ (dagCommit prior ∷ [])
  ; dagCommit = HistorySnapshot.commitId (HistoryTransition.post t)
  ; landauerWitness = moved t hSL
  }

-- An admissible move from the prior's commit preserves provenance; its second-law proof is the witness.
postProvenance-preserves : ∀ t prior (hSL : AdmissibleHistoryTransition t) →
  dagCommit prior ≡ HistorySnapshot.commitId (HistoryTransition.prior t) →
  Preserves t prior (postProvenance t prior hSL)
postProvenance-preserves t prior hSL hPrior = hPrior , refl , refl , hSL , refl
