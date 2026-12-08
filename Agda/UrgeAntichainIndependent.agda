-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --safe #-}

module UrgeAntichainIndependent where

open import Data.Bool using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.Nat using (ℕ; _≡ᵇ_; _<ᵇ_)
open import Data.List using (List; []; _∷_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)

record AntichainWritePath : Set where
  constructor mkAntichainWritePath
  field
    zone   : ℕ
    suffix : ℕ

record ConflictCell : Set where
  constructor mkConflictCell
  field
    id       : ℕ
    writeSet : List AntichainWritePath

record ConflictEdge : Set where
  constructor mkConflictEdge
  field
    left  : ℕ
    right : ℕ

record ConflictGraph : Set where
  constructor mkConflictGraph
  field
    nodes : List ℕ
    edges : List ConflictEdge

data IndependentSetVerdict : Set where
  admit : IndependentSetVerdict

data AntichainIndependentRefusal : Set where
  forkAllocateRefused : AntichainIndependentRefusal
  secondArgminRefused : AntichainIndependentRefusal
  notIndependentSet   : AntichainIndependentRefusal
  conflictingNeighbor : AntichainIndependentRefusal
  greedyMisTheater    : AntichainIndependentRefusal

data AntichainIndependentVerdict : Set where
  independentAdmit    : AntichainIndependentVerdict
  verdictForkRefused  : AntichainIndependentVerdict
  greedyMisRefused    : AntichainIndependentVerdict
  verdictSecondArgmin : AntichainIndependentVerdict

record AntichainAdmissibilityConjunct : Set where
  constructor mkAntichainAdmissibilityConjunct
  field
    independentOk       : Bool
    noForkAllocate      : Bool
    excitementPreserves : Bool

antichainConjunctAdmits : AntichainAdmissibilityConjunct → Bool
antichainConjunctAdmits c =
  AntichainAdmissibilityConjunct.independentOk c
  ∧ AntichainAdmissibilityConjunct.noForkAllocate c
  ∧ AntichainAdmissibilityConjunct.excitementPreserves c

antichainPathsConflictSingle : AntichainWritePath → AntichainWritePath → Bool
antichainPathsConflictSingle p q = AntichainWritePath.zone p ≡ᵇ AntichainWritePath.zone q

anyList : ∀ {A : Set} → (A → Bool) → List A → Bool
anyList _ []       = false
anyList f (x ∷ xs) = f x ∨ anyList f xs

allList : ∀ {A : Set} → (A → Bool) → List A → Bool
allList _ []       = true
allList f (x ∷ xs) = f x ∧ allList f xs

antichainPathsConflict : List AntichainWritePath → List AntichainWritePath → Bool
antichainPathsConflict left right =
  anyList (λ p → anyList (λ q → antichainPathsConflictSingle p q) right) left

canonicalConflictEdge : ℕ → ℕ → ConflictEdge
canonicalConflictEdge a b = if b <ᵇ a then mkConflictEdge b a else mkConflictEdge a b

edgeHitsSelected : ConflictEdge → List ℕ → Bool
edgeHitsSelected e selected =
  anyList (λ n → n ≡ᵇ ConflictEdge.left e) selected
  ∧ anyList (λ n → n ≡ᵇ ConflictEdge.right e) selected

isIndependentSet : List ConflictEdge → List ℕ → Bool
isIndependentSet edges selected = allList (λ e → not (edgeHitsSelected e selected)) edges

validateIndependentSet : ConflictGraph → List ℕ → IndependentSetVerdict ⊎ AntichainIndependentRefusal
validateIndependentSet g selected =
  if isIndependentSet (ConflictGraph.edges g) selected then inj₁ admit else inj₂ notIndependentSet

admitAntichainMember : ConflictCell → ConflictCell → IndependentSetVerdict ⊎ AntichainIndependentRefusal
admitAntichainMember incumbent candidate =
  if antichainPathsConflict (ConflictCell.writeSet incumbent) (ConflictCell.writeSet candidate) then
    inj₂ conflictingNeighbor
  else
    inj₁ admit

evaluateAntichainOperation : Bool → AntichainIndependentVerdict
evaluateAntichainOperation true  = verdictForkRefused
evaluateAntichainOperation false = independentAdmit

evaluateAntichainOperation_forkRefused : evaluateAntichainOperation true ≡ verdictForkRefused
evaluateAntichainOperation_forkRefused = refl

evaluateAntichainOperation_witnessAdmit : evaluateAntichainOperation false ≡ independentAdmit
evaluateAntichainOperation_witnessAdmit = refl

aiPathZoneA : AntichainWritePath
aiPathZoneA = mkAntichainWritePath 1 0

aiPathZoneAX : AntichainWritePath
aiPathZoneAX = mkAntichainWritePath 1 1

aiPathZoneAY : AntichainWritePath
aiPathZoneAY = mkAntichainWritePath 1 2

aiFixtureAccept : ConflictCell
aiFixtureAccept = mkConflictCell 0 (aiPathZoneA ∷ [])

aiFixtureRefuseA : ConflictCell
aiFixtureRefuseA = mkConflictCell 1 (aiPathZoneAX ∷ [])

aiFixtureRefuseB : ConflictCell
aiFixtureRefuseB = mkConflictCell 2 (aiPathZoneAY ∷ [])

aiFixtureEdge01 : ConflictEdge
aiFixtureEdge01 = canonicalConflictEdge 0 1

aiFixtureEdge02 : ConflictEdge
aiFixtureEdge02 = canonicalConflictEdge 0 2

aiFixtureEdge12 : ConflictEdge
aiFixtureEdge12 = canonicalConflictEdge 1 2

aiFixtureGraph : ConflictGraph
aiFixtureGraph = mkConflictGraph (0 ∷ 1 ∷ 2 ∷ []) (aiFixtureEdge01 ∷ aiFixtureEdge02 ∷ aiFixtureEdge12 ∷ [])

aiFixtureConjunct : AntichainAdmissibilityConjunct
aiFixtureConjunct = mkAntichainAdmissibilityConjunct true true true

aiFixture_acceptOnlyIndependent : validateIndependentSet aiFixtureGraph (0 ∷ []) ≡ inj₁ admit
aiFixture_acceptOnlyIndependent = refl

aiFixture_acceptRefuseA_conflicts : admitAntichainMember aiFixtureAccept aiFixtureRefuseA ≡ inj₂ conflictingNeighbor
aiFixture_acceptRefuseA_conflicts = refl

aiFixture_acceptRefuseB_conflicts : admitAntichainMember aiFixtureAccept aiFixtureRefuseB ≡ inj₂ conflictingNeighbor
aiFixture_acceptRefuseB_conflicts = refl

aiFixture_pathsConflict_acceptA : antichainPathsConflict (ConflictCell.writeSet aiFixtureAccept) (ConflictCell.writeSet aiFixtureRefuseA) ≡ true
aiFixture_pathsConflict_acceptA = refl

aiFixture_notIndependentPair : validateIndependentSet aiFixtureGraph (0 ∷ 1 ∷ []) ≡ inj₂ notIndependentSet
aiFixture_notIndependentPair = refl

aiFixture_conjunctAdmits : antichainConjunctAdmits aiFixtureConjunct ≡ true
aiFixture_conjunctAdmits = refl

record AntichainHistoryMove : Set₁ where
  constructor mkAntichainHistoryMove
  field
    independentOk       : Set
    noForkAllocate      : Set
    excitementPreserves : Set

admissibleAntichainIndependent : AntichainHistoryMove → Set
admissibleAntichainIndependent h =
  AntichainHistoryMove.independentOk h
  × AntichainHistoryMove.noForkAllocate h
  × AntichainHistoryMove.excitementPreserves h

admissibleAntichainIndependent_intro :
  (h : AntichainHistoryMove)
  → AntichainHistoryMove.independentOk h
  → AntichainHistoryMove.noForkAllocate h
  → AntichainHistoryMove.excitementPreserves h
  → admissibleAntichainIndependent h
admissibleAntichainIndependent_intro _ hi hf he = hi , hf , he

antichainIndependent_positiveRefuseNotSilent : evaluateAntichainOperation true ≢ independentAdmit
antichainIndependent_positiveRefuseNotSilent ()
