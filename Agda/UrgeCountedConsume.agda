-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --safe #-}

-- | Constructive Agda twin of Lean/UrgeCountedConsume.lean (all 13 items).
module UrgeCountedConsume where

open import Data.Bool using (Bool; true; false; if_then_else_; _∧_; not)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; length)
open import Data.Nat using (ℕ; zero; suc; _≡ᵇ_)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

data CountedDomainProvenance : Set where
  cdCounted : CountedDomainProvenance

record CountedDomain : Set where
  constructor mkCD
  field
    scope       : List ℕ
    cardinality : ℕ
    exclusions  : List ℕ
    provenance  : CountedDomainProvenance

record CountedScannedClaim (V : Set) : Set where
  constructor mkCSC
  field
    value  : V
    domain : CountedDomain

record CountedScanWalk : Set where
  constructor mkCSW
  field
    walkScope      : List ℕ
    walkExclusions : List ℕ

countedScanWalkEmpty : CountedScanWalk
countedScanWalkEmpty = mkCSW [] []

countedNatInb : ℕ → List ℕ → Bool
countedNatInb _ []       = false
countedNatInb n (x ∷ xs) = if n ≡ᵇ x then true else countedNatInb n xs

countedScanTouch : CountedScanWalk → ℕ → CountedScanWalk
countedScanTouch w pid =
  if countedNatInb pid (CountedScanWalk.walkScope w)
    then w
    else mkCSW (pid ∷ CountedScanWalk.walkScope w) (CountedScanWalk.walkExclusions w)

data CountedDomainError : Set where
  handFilledRefused   : CountedDomainError
  cardinalityMismatch : ℕ → ℕ → CountedDomainError
  emptyScan           : CountedDomainError

data CountedConsumeRefusal : Set where
  authorDomainNew  : CountedConsumeRefusal
  handFilledDomain : CountedConsumeRefusal
  refusalEmptyScan : CountedConsumeRefusal
  secondArgmin     : CountedConsumeRefusal

data CountedConsumeVerdict : Set where
  scanOk              : CountedConsumeVerdict
  authorDomainRefused : CountedConsumeVerdict
  handFillRefused     : CountedConsumeVerdict
  inadmissible        : CountedConsumeVerdict

data CountedConsumeAdmit : Set where
  admitted : CountedConsumeAdmit
  refused  : CountedConsumeRefusal → CountedConsumeAdmit

countedCardinalityFromWalk : CountedScanWalk → ℕ
countedCardinalityFromWalk w = length (CountedScanWalk.walkScope w)

countedDomainFromWalk : CountedScanWalk → CountedDomain
countedDomainFromWalk w =
  mkCD (CountedScanWalk.walkScope w) (countedCardinalityFromWalk w) (CountedScanWalk.walkExclusions w) cdCounted

verifyCountedDomain : CountedDomain → CountedDomain ⊎ CountedDomainError
verifyCountedDomain d with CountedDomain.provenance d
... | cdCounted =
  if CountedDomain.cardinality d ≡ᵇ length (CountedDomain.scope d)
    then inj₁ d
    else inj₂ (cardinalityMismatch (CountedDomain.cardinality d) (length (CountedDomain.scope d)))

scanCountingFinalize : CountedScanWalk → CountedDomain ⊎ CountedDomainError
scanCountingFinalize w =
  if countedCardinalityFromWalk w ≡ᵇ 0
    then inj₂ emptyScan
    else verifyCountedDomain (countedDomainFromWalk w)

scanCounting : ∀ {V : Set} → CountedScanWalk → V → CountedScannedClaim V ⊎ CountedDomainError
scanCounting w v with scanCountingFinalize w
... | inj₁ d = inj₁ (mkCSC v d)
... | inj₂ e = inj₂ e

evaluateCountedDomainOperation : Bool → CountedConsumeVerdict
evaluateCountedDomainOperation true  = authorDomainRefused
evaluateCountedDomainOperation false = scanOk

domainToAdmit : CountedDomain → CountedConsumeAdmit
domainToAdmit d with verifyCountedDomain d
... | inj₁ _                        = admitted
... | inj₂ handFilledRefused        = refused handFilledDomain
... | inj₂ (cardinalityMismatch _ _) = refused handFilledDomain
... | inj₂ emptyScan                = refused refusalEmptyScan

admitScannedClaim : ∀ {V : Set} → CountedScannedClaim V → CountedConsumeAdmit
admitScannedClaim c = domainToAdmit (CountedScannedClaim.domain c)

record CountedAdmissibilityConjunct : Set where
  constructor mkCAC
  field
    gateOk              : Bool
    scannerEmitted      : Bool
    excitementPreserves : Bool

countedConjunctAdmits : CountedAdmissibilityConjunct → Bool
countedConjunctAdmits c =
  CountedAdmissibilityConjunct.gateOk c ∧
  CountedAdmissibilityConjunct.scannerEmitted c ∧
  CountedAdmissibilityConjunct.excitementPreserves c

applyCountedConsumeMorphism : ∀ {V : Set} → CountedScannedClaim V → CountedAdmissibilityConjunct →
  Bool → Bool → CountedScannedClaim V ⊎ CountedConsumeRefusal
applyCountedConsumeMorphism _ _ _ true = inj₂ authorDomainNew
applyCountedConsumeMorphism claim conj excSel false with countedConjunctAdmits conj
... | false = inj₂ handFilledDomain
... | true with verifyCountedDomain (CountedScannedClaim.domain claim)
...   | inj₂ _ = inj₂ handFilledDomain
...   | inj₁ _ = if not excSel then inj₂ secondArgmin else inj₁ claim

countedFixtureWalk : CountedScanWalk
countedFixtureWalk = countedScanTouch (countedScanTouch countedScanWalkEmpty 1) 2

countedFixtureDomain : CountedDomain
countedFixtureDomain = countedDomainFromWalk countedFixtureWalk

countedFixtureClaim : CountedScannedClaim ℕ
countedFixtureClaim = mkCSC 7 countedFixtureDomain

countedFixtureConjunct : CountedAdmissibilityConjunct
countedFixtureConjunct = mkCAC true true true

countedFixtureHandFilled : CountedDomain
countedFixtureHandFilled = mkCD (1 ∷ 2 ∷ []) 11809 [] cdCounted

record CountedHistoryMove : Set₁ where
  constructor mkCHM
  field
    gateChecked    : Set
    scannerEmitted : Set
    provenanceOk   : Set

-- Predicate 1: admissibleCountedConsume
admissibleCountedConsume : CountedHistoryMove → Set
admissibleCountedConsume h =
  CountedHistoryMove.gateChecked h ×
  (CountedHistoryMove.scannerEmitted h × CountedHistoryMove.provenanceOk h)

-- ---- All 12 Theorems ----

countedAuthorDomainRefused : evaluateCountedDomainOperation true ≡ authorDomainRefused
countedAuthorDomainRefused = refl

countedScanOkWhenNotAuthor : evaluateCountedDomainOperation false ≡ scanOk
countedScanOkWhenNotAuthor = refl

scanCountingFinalizeEmpty : scanCountingFinalize countedScanWalkEmpty ≡ inj₂ emptyScan
scanCountingFinalizeEmpty = refl

countedFixtureScannerEmittedOk : verifyCountedDomain countedFixtureDomain ≡ inj₁ countedFixtureDomain
countedFixtureScannerEmittedOk = refl

countedFixtureHandFillRefused : domainToAdmit countedFixtureHandFilled ≡ refused handFilledDomain
countedFixtureHandFillRefused = refl

countedFixtureAuthorDomainRefused :
  applyCountedConsumeMorphism countedFixtureClaim countedFixtureConjunct true true ≡ inj₂ authorDomainNew
countedFixtureAuthorDomainRefused = refl

countedFixtureApplyMorphismOk :
  applyCountedConsumeMorphism countedFixtureClaim countedFixtureConjunct true false ≡ inj₁ countedFixtureClaim
countedFixtureApplyMorphismOk = refl

countedFixtureAdmitScannedClaimOk : admitScannedClaim countedFixtureClaim ≡ admitted
countedFixtureAdmitScannedClaimOk = refl

countedFixtureScanCountingOk : scanCounting countedFixtureWalk 7 ≡ inj₁ countedFixtureClaim
countedFixtureScanCountingOk = refl

countedFixtureCardinalityMatchesScope :
  CountedDomain.cardinality countedFixtureDomain ≡ length (CountedDomain.scope countedFixtureDomain)
countedFixtureCardinalityMatchesScope = refl

admissibleCountedConsume-intro : ∀ h →
  CountedHistoryMove.gateChecked h →
  CountedHistoryMove.scannerEmitted h →
  CountedHistoryMove.provenanceOk h →
  admissibleCountedConsume h
admissibleCountedConsume-intro _ hg hs hp = hg , (hs , hp)

countedConsumePositiveRefuseNotSilent : evaluateCountedDomainOperation true ≡ scanOk → ⊥
countedConsumePositiveRefuseNotSilent ()
