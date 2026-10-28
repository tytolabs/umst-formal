-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- Twin of Lean/Urge/FrugalMi.lean: a frugal mutual-information observation on the paired local and mesh carrier. A
-- Landauer-proof operation is refused and any other is an observation; the pairwise mutual information
-- H(X) + H(Y) - H(X,Y) is defined when the joint entropy is at most the sum; an observation on the acting coalgebra is
-- admitted only for a paired carrier, a positive mutual information and no witness deficit, each other case a typed
-- refusal. No postulate.

module UrgeFrugalMi where

open import Data.Bool using (Bool; true; false; not; _∧_; if_then_else_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _+_; _∸_; _≤ᵇ_; _<ᵇ_; _≡ᵇ_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)

record FrugalLocalState : Set where
  constructor mkFrugalLocalState
  field
    commitHead  : ℕ
    entropyBits : ℕ

record FrugalMeshState : Set where
  constructor mkFrugalMeshState
  field
    replicaSeq        : ℕ
    gossipEntropyBits : ℕ

record FrugalLocalMeshState : Set where
  constructor mkFrugalLocalMeshState
  field
    localState : FrugalLocalState
    meshState  : FrugalMeshState

data FrugalLocalMeshCoalgebra : Set where
  localOnly : FrugalLocalState → FrugalLocalMeshCoalgebra
  meshOnly  : FrugalMeshState → FrugalLocalMeshCoalgebra
  paired    : FrugalLocalMeshState → FrugalLocalMeshCoalgebra

frugalCoalgebraRequiresPaired : FrugalLocalMeshCoalgebra → Bool
frugalCoalgebraRequiresPaired (paired _) = true
frugalCoalgebraRequiresPaired _          = false

frugalLocalMeshDeconstruct : FrugalLocalMeshState → FrugalLocalMeshCoalgebra
frugalLocalMeshDeconstruct s = paired s

record FrugalMiObservation : Set where
  constructor mkFrugalMiObservation
  field
    requiredBits : ℕ
    observedBits : ℕ

data FrugalMiRefusal : Set where
  landauerProofRefused landauerKernelForkRefused mutualInformationZero meshAbsentWhenPairedRequired
    inconsistentEntropies : FrugalMiRefusal
  witnessDeficit : ℕ → ℕ → FrugalMiRefusal

data FrugalMiVerdict : Set where
  observationOk verdictLandauerProofRefused inadmissible : FrugalMiVerdict

pairwiseMiBitsNat : ℕ → ℕ → ℕ → Maybe ℕ
pairwiseMiBitsNat hLocal hMesh jointEntropy =
  if jointEntropy ≤ᵇ (hLocal + hMesh) then just ((hLocal + hMesh) ∸ jointEntropy) else nothing

record FrugalMiAdmissibilityConjunct : Set where
  constructor mkFrugalConjunct
  field
    gateOk              : Bool
    miPositive          : Bool
    excitementPreserves : Bool
open FrugalMiAdmissibilityConjunct

frugalConjunctAdmits : FrugalMiAdmissibilityConjunct → Bool
frugalConjunctAdmits c = gateOk c ∧ miPositive c ∧ excitementPreserves c

evaluateFrugalMiOperation : Bool → FrugalMiVerdict
evaluateFrugalMiOperation isLandauerProof = if isLandauerProof then verdictLandauerProofRefused else observationOk

refuseLandauerProof : FrugalMiRefusal
refuseLandauerProof = landauerProofRefused

refuseLandauerKernelFork : FrugalMiRefusal
refuseLandauerKernelFork = landauerKernelForkRefused

frugalMiObservationMk : ℕ → ℕ → FrugalMiObservation
frugalMiObservationMk = mkFrugalMiObservation

private
  onMi : ℕ → ℕ → Maybe ℕ → FrugalMiObservation ⊎ FrugalMiRefusal
  onMi required observed nothing   = inj₂ inconsistentEntropies
  onMi required observed (just mi) =
    if mi ≡ᵇ 0 then inj₂ mutualInformationZero
    else if observed <ᵇ required then inj₂ (witnessDeficit required observed)
    else inj₁ (frugalMiObservationMk required observed)

observeFrugalMiFromCoalgebra : FrugalLocalMeshCoalgebra → ℕ → ℕ → ℕ → ℕ → ℕ → FrugalMiAdmissibilityConjunct →
  FrugalMiObservation ⊎ FrugalMiRefusal
observeFrugalMiFromCoalgebra coalgebra hLocal hMesh jointEntropy required observed conjunct =
  if not (frugalConjunctAdmits conjunct) then inj₂ inconsistentEntropies
  else if not (frugalCoalgebraRequiresPaired coalgebra) then inj₂ meshAbsentWhenPairedRequired
  else onMi required observed (pairwiseMiBitsNat hLocal hMesh jointEntropy)

frugalMiLandauerProofRefused : evaluateFrugalMiOperation true ≡ verdictLandauerProofRefused
frugalMiLandauerProofRefused = refl

frugalMiObservationOkWhenNotLandauer : evaluateFrugalMiOperation false ≡ observationOk
frugalMiObservationOkWhenNotLandauer = refl

pairwiseMiFixturePaired : pairwiseMiBitsNat 4 3 5 ≡ just 2
pairwiseMiFixturePaired = refl

pairwiseMiFixtureZero : pairwiseMiBitsNat 2 2 4 ≡ just 0
pairwiseMiFixtureZero = refl

frugalFixtureLocal : FrugalLocalState
frugalFixtureLocal = mkFrugalLocalState 7 4

frugalFixtureMesh : FrugalMeshState
frugalFixtureMesh = mkFrugalMeshState 3 3

frugalFixturePaired : FrugalLocalMeshState
frugalFixturePaired = mkFrugalLocalMeshState frugalFixtureLocal frugalFixtureMesh

frugalFixtureCoalgebra : FrugalLocalMeshCoalgebra
frugalFixtureCoalgebra = frugalLocalMeshDeconstruct frugalFixturePaired

frugalFixtureConjunct : FrugalMiAdmissibilityConjunct
frugalFixtureConjunct = mkFrugalConjunct true true true

frugalFixturePairedObservationOk :
  observeFrugalMiFromCoalgebra frugalFixtureCoalgebra 4 3 5 2 2 frugalFixtureConjunct ≡ inj₁ (frugalMiObservationMk 2 2)
frugalFixturePairedObservationOk = refl

frugalFixtureMeshAbsentRefused :
  observeFrugalMiFromCoalgebra (localOnly frugalFixtureLocal) 4 3 5 2 2 frugalFixtureConjunct ≡ inj₂ meshAbsentWhenPairedRequired
frugalFixtureMeshAbsentRefused = refl

frugalFixtureMiZeroRefused :
  observeFrugalMiFromCoalgebra frugalFixtureCoalgebra 2 2 4 2 2 frugalFixtureConjunct ≡ inj₂ mutualInformationZero
frugalFixtureMiZeroRefused = refl

frugalFixtureWitnessDeficitRefused :
  observeFrugalMiFromCoalgebra frugalFixtureCoalgebra 4 3 5 3 2 frugalFixtureConjunct ≡ inj₂ (witnessDeficit 3 2)
frugalFixtureWitnessDeficitRefused = refl

frugalFixtureCoalgebraRequiresPaired : frugalCoalgebraRequiresPaired frugalFixtureCoalgebra ≡ true
frugalFixtureCoalgebraRequiresPaired = refl

frugalMiPositiveRefuseNotSilent : evaluateFrugalMiOperation true ≢ observationOk
frugalMiPositiveRefuseNotSilent ()

frugalMiActingCoalgebraNotLandauerProof : refuseLandauerProof ≢ landauerKernelForkRefused
frugalMiActingCoalgebraNotLandauerProof ()
