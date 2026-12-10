-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --safe #-}

-- | Constructive Agda twin of Lean/Urge/ClosedLoopWitness.lean (all 15 items).
module UrgeClosedLoopWitness where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥)
open import Data.Integer as ℤ using (+_; _<?_; +<+)
open import Data.List using (List; []; _∷_; _++_; length; filter)
open import Data.Nat using (ℕ; zero; suc; _+_; _*_; z<s)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Rational as ℚ using (ℚ; 0ℚ; 1ℚ; _-_; _<_; mkℚ)
open import Data.String using (String)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (does)

-- ---- Section 1: Residue tags + messy witness carriers ----

data Residue : Set where
  noCandidates        : Residue
  allInadmissible     : Residue
  allExcludedByCBF    : Residue
  allExcludedByDEC    : Residue
  untaggedConstant    : Residue
  noStrictImprovement : Residue

residueConstructorTag : Residue → String
residueConstructorTag noCandidates        = "NoCandidates"
residueConstructorTag allInadmissible     = "AllInadmissible"
residueConstructorTag allExcludedByCBF    = "AllExcludedByCbf"
residueConstructorTag allExcludedByDEC    = "AllExcludedByDec"
residueConstructorTag untaggedConstant    = "UntaggedConstant"
residueConstructorTag noStrictImprovement = "NoStrictImprovement"

noCandidates-tag : residueConstructorTag noCandidates ≡ "NoCandidates"
noCandidates-tag = refl

allInadmissible-tag : residueConstructorTag allInadmissible ≡ "AllInadmissible"
allInadmissible-tag = refl

allExcludedByCBF-tag : residueConstructorTag allExcludedByCBF ≡ "AllExcludedByCbf"
allExcludedByCBF-tag = refl

allExcludedByDEC-tag : residueConstructorTag allExcludedByDEC ≡ "AllExcludedByDec"
allExcludedByDEC-tag = refl

untaggedConstant-tag : residueConstructorTag untaggedConstant ≡ "UntaggedConstant"
untaggedConstant-tag = refl

noStrictImprovement-tag : residueConstructorTag noStrictImprovement ≡ "NoStrictImprovement"
noStrictImprovement-tag = refl

record ClosedLoopResidueCounts : Set where
  constructor mkCLRC
  field
    noCandidatesCnt        : ℕ
    allInadmissibleCnt     : ℕ
    allExcludedByCBFCnt    : ℕ
    allExcludedByDECCnt    : ℕ
    untaggedConstantCnt    : ℕ
    noStrictImprovementCnt : ℕ

countsZero : ClosedLoopResidueCounts
countsZero = mkCLRC 0 0 0 0 0 0

countsTotal : ClosedLoopResidueCounts → ℕ
countsTotal c =
  ClosedLoopResidueCounts.noCandidatesCnt c +
  ClosedLoopResidueCounts.allInadmissibleCnt c +
  ClosedLoopResidueCounts.allExcludedByCBFCnt c +
  ClosedLoopResidueCounts.allExcludedByDECCnt c +
  ClosedLoopResidueCounts.untaggedConstantCnt c +
  ClosedLoopResidueCounts.noStrictImprovementCnt c

closedLoopResidueCountOf : ClosedLoopResidueCounts → Residue → ℕ
closedLoopResidueCountOf c noCandidates        = ClosedLoopResidueCounts.noCandidatesCnt c
closedLoopResidueCountOf c allInadmissible     = ClosedLoopResidueCounts.allInadmissibleCnt c
closedLoopResidueCountOf c allExcludedByCBF    = ClosedLoopResidueCounts.allExcludedByCBFCnt c
closedLoopResidueCountOf c allExcludedByDEC    = ClosedLoopResidueCounts.allExcludedByDECCnt c
closedLoopResidueCountOf c untaggedConstant    = ClosedLoopResidueCounts.untaggedConstantCnt c
closedLoopResidueCountOf c noStrictImprovement = ClosedLoopResidueCounts.noStrictImprovementCnt c

incrementClosedLoopResidueCount : ClosedLoopResidueCounts → Residue → ClosedLoopResidueCounts
incrementClosedLoopResidueCount (mkCLRC a b c d e f) noCandidates        = mkCLRC (suc a) b c d e f
incrementClosedLoopResidueCount (mkCLRC a b c d e f) allInadmissible     = mkCLRC a (suc b) c d e f
incrementClosedLoopResidueCount (mkCLRC a b c d e f) allExcludedByCBF    = mkCLRC a b (suc c) d e f
incrementClosedLoopResidueCount (mkCLRC a b c d e f) allExcludedByDEC    = mkCLRC a b c (suc d) e f
incrementClosedLoopResidueCount (mkCLRC a b c d e f) untaggedConstant    = mkCLRC a b c d (suc e) f
incrementClosedLoopResidueCount (mkCLRC a b c d e f) noStrictImprovement = mkCLRC a b c d e (suc f)

record ObservedDeltaF : Set where
  constructor mkODF
  field
    src      : ℚ
    observed : ℚ

observedDeltaF : ObservedDeltaF → ℚ
observedDeltaF d = ObservedDeltaF.observed d - ObservedDeltaF.src d

observedDeltaFCompute : ℚ → ℚ → ℚ
observedDeltaFCompute src obs = obs - src

observedDeltaF-eq-compute : ∀ d → observedDeltaF d ≡ observedDeltaFCompute (ObservedDeltaF.src d) (ObservedDeltaF.observed d)
observedDeltaF-eq-compute _ = refl

record MessyWitness : Set where
  constructor mkMW
  field
    counts        : ClosedLoopResidueCounts
    observedDelta : List ObservedDeltaF

emptyMessyWitness : MessyWitness
emptyMessyWitness = mkMW countsZero []

addMessyObservedDelta : MessyWitness → ObservedDeltaF → MessyWitness
addMessyObservedDelta (mkMW c ds) d = mkMW c (ds ++ (d ∷ []))

recordMessyResidue : MessyWitness → Residue → MessyWitness
recordMessyResidue (mkMW c ds) r = mkMW (incrementClosedLoopResidueCount c r) ds

record ExcitementOccupancyFeedback : Set where
  constructor mkEOF
  field
    residueTotal       : ℕ
    deltaFSteps        : ℕ
    occupancySurrogate : ℕ

occupancyFromWitness : MessyWitness → ExcitementOccupancyFeedback
occupancyFromWitness w =
  let rt = countsTotal (MessyWitness.counts w)
      ds = length (MessyWitness.observedDelta w)
  in mkEOF rt ds (rt * 1000 + ds)

-- ---- Section 2: Typed refusal + strict improvement ----

data ClosedLoopRefusal : Set where
  excitementResidue : Residue → ClosedLoopRefusal
  secondArgmin      : ClosedLoopRefusal
  f64DeltaF         : ClosedLoopRefusal
  openLoopIsolation : ClosedLoopRefusal

data ClosedLoopStepVerdict : Set where
  accepted : ExcitementOccupancyFeedback → ClosedLoopStepVerdict
  refused  : ClosedLoopRefusal → ClosedLoopStepVerdict

refuseClosedLoopF64DeltaF : ⊥ ⊎ ClosedLoopRefusal
refuseClosedLoopF64DeltaF = inj₂ f64DeltaF

refuseClosedLoopOpenLoopIsolation : ⊥ ⊎ ClosedLoopRefusal
refuseClosedLoopOpenLoopIsolation = inj₂ openLoopIsolation

record ThermoState : Set where
  constructor mkTS
  field
    mass       : ℚ
    freeEnergy : ℚ
    entropy    : ℚ
    temp       : ℚ

record JointThermoSpec : Set where
  constructor mkJTS
  field
    internalEnergy  : ThermoState → ℚ
    entropy         : ThermoState → ℚ
    mutualInfo      : ThermoState → ℚ
    temperature     : ThermoState → ℚ
    temperature-pos : ∀ s → 0ℚ < temperature s

closedLoopJointThermo : JointThermoSpec
closedLoopJointThermo =
  mkJTS ThermoState.freeEnergy (λ _ → 0ℚ) (λ _ → 0ℚ) (λ _ → 1ℚ) (λ _ → ℚ.*<* (+<+ z<s))

record Cand : Set where
  constructor mkCand
  field
    cid : ℕ
    tgt : ThermoState

qltBool : ℚ → ℚ → Bool
qltBool a b = does (ℤ._*_ (ℚ.↥ a) (+ ℚ.↧ₙ b) <? ℤ._*_ (ℚ.↥ b) (+ ℚ.↧ₙ a))

strictImprovement : ThermoState → Cand → Bool
strictImprovement src c = qltBool (ThermoState.freeEnergy (Cand.tgt c)) (ThermoState.freeEnergy src)

filterBool : ∀ {A : Set} → (A → Bool) → List A → List A
filterBool _ [] = []
filterBool p (x ∷ xs) with p x
... | true  = x ∷ filterBool p xs
... | false = filterBool p xs

strictImprovementSuccessors : ThermoState → List Cand → List Cand
strictImprovementSuccessors src cs = filterBool (strictImprovement src) cs

closedLoopSelectList : ThermoState → List Cand → Cand ⊎ Residue
closedLoopSelectList _ []       = inj₂ noCandidates
closedLoopSelectList _ (c ∷ _)  = inj₁ c

closedLoopEmpty : ∀ prior → closedLoopSelectList prior [] ≡ inj₂ noCandidates
closedLoopEmpty _ = refl

observedDeltaFFromCand : ThermoState → Cand → ObservedDeltaF
observedDeltaFFromCand src c = mkODF (ThermoState.freeEnergy src) (ThermoState.freeEnergy (Cand.tgt c))

witnessClosedLoopStep : MessyWitness → ThermoState → List Cand → MessyWitness × ClosedLoopStepVerdict
witnessClosedLoopStep w src [] with closedLoopSelectList src []
... | inj₁ _ = w , refused (excitementResidue noCandidates)
... | inj₂ r = recordMessyResidue w r , refused (excitementResidue r)
witnessClosedLoopStep w src (c ∷ cs) with strictImprovementSuccessors src (c ∷ cs)
... | [] = recordMessyResidue w noStrictImprovement , refused (excitementResidue noStrictImprovement)
... | improving with closedLoopSelectList src improving
...   | inj₁ chosen =
          let w' = addMessyObservedDelta w (observedDeltaFFromCand src chosen)
          in w' , accepted (occupancyFromWitness w')
...   | inj₂ r = recordMessyResidue w r , refused (excitementResidue r)

-- ---- Section 3: Fixtures & witness theorems ----

fromNat : ℕ → ℚ
fromNat zero    = 0ℚ
fromNat (suc n) = ℚ._+_ 1ℚ (fromNat n)

acceptSrc : ThermoState
acceptSrc = mkTS (fromNat 2400) (fromNat 10) 0ℚ 0ℚ

acceptTgt : ThermoState
acceptTgt = mkTS (fromNat 2400) (fromNat 3) 0ℚ 0ℚ

acceptCandidate : Cand
acceptCandidate = mkCand 1 acceptTgt

refuseSrc : ThermoState
refuseSrc = mkTS (fromNat 2400) (fromNat 2) 0ℚ 0ℚ

refuseTgt : ThermoState
refuseTgt = refuseSrc

refuseCandidate : Cand
refuseCandidate = mkCand 0 refuseTgt

fixtureStrictImprovementAccept : strictImprovement acceptSrc acceptCandidate ≡ true
fixtureStrictImprovementAccept = refl

fixtureStrictImprovementRefuse : strictImprovement refuseSrc refuseCandidate ≡ false
fixtureStrictImprovementRefuse = refl

fixtureAcceptRecordsDelta :
  (strictImprovement acceptSrc acceptCandidate ≡ true) ×
  (occupancyFromWitness
    (addMessyObservedDelta emptyMessyWitness
      (observedDeltaFFromCand acceptSrc acceptCandidate)) ≡
    mkEOF 0 1 1)
fixtureAcceptRecordsDelta = refl , refl

fixtureRefuseNoCandidates :
  let p = witnessClosedLoopStep emptyMessyWitness acceptSrc []
  in (proj₂ p ≡ refused (excitementResidue noCandidates)) ×
     (closedLoopResidueCountOf (MessyWitness.counts (proj₁ p)) noCandidates ≡ 1)
fixtureRefuseNoCandidates = refl , refl

refuseF64DeltaFPositive : refuseClosedLoopF64DeltaF ≡ inj₂ f64DeltaF
refuseF64DeltaFPositive = refl

refuseOpenLoopIsolationPositive : refuseClosedLoopOpenLoopIsolation ≡ inj₂ openLoopIsolation
refuseOpenLoopIsolationPositive = refl

