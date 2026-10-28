-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- Twin of Lean/Urge/ExactAlgCoeffs.lean: an exact rational coefficient slot on the history carrier. A coefficient is
-- admitted only with a non-zero denominator (a zero denominator is a typed refusal), its witness keeps its exact
-- value, attaching it to a carrier sets the carrier's exact-algorithm factor, and a history move is admissible when
-- its gate, denominator and provenance conditions hold. Over Agda/UrgeCarrierProduct.agda; no postulate.

module UrgeExactAlgCoeffs where

open import Data.Bool using (Bool; true; false; not; _∧_; if_then_else_)
open import Data.Integer using (ℤ; +_)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_×_; _,_)
open import Data.Rational using (ℚ; 0ℚ; _/_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)

open import Concrete.Gate using (ThermodynamicState; mkState)
open import UrgeAdmitKleisli using (HistorySnapshot)
open import UrgeCarrierProduct

-- The exact rational coefficient: numerator, denominator and operation tag.
record ExactAlgCoeff : Set where
  constructor mkExactAlgCoeff
  field
    num        : ℤ
    den        : ℕ
    coeffOpTag : ℕ
open ExactAlgCoeff

-- Coefficients attached to a history-carrier content id.
record CarrierExactAlgCoeffs : Set where
  constructor mkCarrierExactAlgCoeffs
  field
    contentId : ℕ
    coeff     : ExactAlgCoeff
open CarrierExactAlgCoeffs

-- The witness a coefficient morphism preserves.
record ExactAlgCoeffWitness : Set where
  constructor mkExactAlgCoeffWitness
  field
    wContentId : ℕ
    wValue     : ℚ
    wOpTag     : ℕ
open ExactAlgCoeffWitness

-- A coefficient morphism: an admitted carrier slot update.
record ExactAlgCoeffMorphism : Set₁ where
  constructor mkExactAlgCoeffMorphism
  field
    morphismFrom       : CarrierExactAlgCoeffs
    morphismToCarrier  : HistoryCarrier
    morphismWitness    : ExactAlgCoeffWitness
    excitementSelected : Bool

-- The typed refusals of the coefficient slot.
data ExactAlgCoeffsRefusal : Set where
  f64IdentityTheater zeroDenominator exactAlgAbsent secondArgmin : ExactAlgCoeffsRefusal
  gateRejected : ℕ → ExactAlgCoeffsRefusal

data ExactAlgCoeffsVerdict : Set where
  admitted f64TheaterRefused zeroDenRefused inadmissible : ExactAlgCoeffsVerdict

-- The exact value num / den; a zero denominator gives zero, as Lean's rational division does.
exactAlgCoeffValue : ExactAlgCoeff → ℚ
exactAlgCoeffValue c with den c
... | zero  = 0ℚ
... | suc d = num c / suc d

exactAlgCoeffDenNonzero : ExactAlgCoeff → Bool
exactAlgCoeffDenNonzero c with den c
... | zero  = false
... | suc _ = true

exactAlgCoeffToExactAlg : ExactAlgCoeff → ExactAlg
exactAlgCoeffToExactAlg c = mkExactAlg (exactAlgCoeffValue c) (coeffOpTag c)

attachExactAlgCoeff : HistoryCarrier → ExactAlgCoeff → HistoryCarrier
attachExactAlgCoeff carrier c =
  carrierMk (umstProj carrier) (stampProj carrier) (sdfFRepProj carrier) (exactAlgCoeffToExactAlg c) (witnessProj carrier)

record ExactAlgCoeffAdmissibilityConjunct : Set where
  constructor mkConjunct
  field
    gateOk              : Bool
    denNonzero          : Bool
    excitementPreserves : Bool
open ExactAlgCoeffAdmissibilityConjunct

exactAlgCoeffConjunctAdmits : ExactAlgCoeffAdmissibilityConjunct → Bool
exactAlgCoeffConjunctAdmits c = gateOk c ∧ denNonzero c ∧ excitementPreserves c

evaluateZeroDenominator : Bool → ExactAlgCoeffsVerdict
evaluateZeroDenominator isZeroDen = if isZeroDen then zeroDenRefused else admitted

witnessFromCarrierCoeffs : CarrierExactAlgCoeffs → ExactAlgCoeffWitness
witnessFromCarrierCoeffs c = mkExactAlgCoeffWitness (contentId c) (exactAlgCoeffValue (coeff c)) (coeffOpTag (coeff c))

admitCarrierExactAlg : CarrierExactAlgCoeffs → CarrierExactAlgCoeffs ⊎ ExactAlgCoeffsRefusal
admitCarrierExactAlg c = if exactAlgCoeffDenNonzero (coeff c) then inj₁ c else inj₂ zeroDenominator

applyExactAlgCoeffMorphism : CarrierExactAlgCoeffs → HistoryCarrier → ExactAlgCoeffAdmissibilityConjunct → Bool →
  ExactAlgCoeffMorphism ⊎ ExactAlgCoeffsRefusal
applyExactAlgCoeffMorphism coeffs carrier conjunct selected with exactAlgCoeffConjunctAdmits conjunct
... | false = inj₂ (gateRejected 0)
... | true with admitCarrierExactAlg coeffs
...   | inj₂ r = inj₂ r
...   | inj₁ a = if not selected then inj₂ exactAlgAbsent
                 else inj₁ (mkExactAlgCoeffMorphism a (attachExactAlgCoeff carrier (coeff a)) (witnessFromCarrierCoeffs a) selected)

exactAlgFixtureCoeff : ExactAlgCoeff
exactAlgFixtureCoeff = mkExactAlgCoeff (+ 3) 2 1

exactAlgFixtureZeroDen : ExactAlgCoeff
exactAlgFixtureZeroDen = mkExactAlgCoeff (+ 1) 0 0

exactAlgFixtureCarrierCoeffs : CarrierExactAlgCoeffs
exactAlgFixtureCarrierCoeffs = mkCarrierExactAlgCoeffs 1 exactAlgFixtureCoeff

exactAlgFixtureZeroDenCoeffs : CarrierExactAlgCoeffs
exactAlgFixtureZeroDenCoeffs = mkCarrierExactAlgCoeffs 1 exactAlgFixtureZeroDen

exactAlgFixtureState : ThermodynamicState
exactAlgFixtureState = mkState (+ 2400 / 1) 0ℚ 0ℚ 0ℚ

exactAlgFixtureSnapshot : HistorySnapshot
exactAlgFixtureSnapshot = record { commitId = 1 ; snapHead = exactAlgFixtureState }

exactAlgFixtureStamp : UcrsStamp
exactAlgFixtureStamp = wallOnlyStamp 42

exactAlgFixtureSdf : SdfFRep
exactAlgFixtureSdf = mkSdfFRep 5381 1

exactAlgFixtureExactAlg : ExactAlg
exactAlgFixtureExactAlg = exactAlgCoeffToExactAlg exactAlgFixtureCoeff

exactAlgFixtureCarrier : HistoryCarrier
exactAlgFixtureCarrier =
  carrierMk exactAlgFixtureSnapshot exactAlgFixtureStamp exactAlgFixtureSdf exactAlgFixtureExactAlg satisfiedWitness

exactAlgFixtureConjunct : ExactAlgCoeffAdmissibilityConjunct
exactAlgFixtureConjunct = mkConjunct true true true

exactAlgFixtureAdmitOk : admitCarrierExactAlg exactAlgFixtureCarrierCoeffs ≡ inj₁ exactAlgFixtureCarrierCoeffs
exactAlgFixtureAdmitOk = refl

exactAlgFixtureZeroDenRefused : admitCarrierExactAlg exactAlgFixtureZeroDenCoeffs ≡ inj₂ zeroDenominator
exactAlgFixtureZeroDenRefused = refl

exactAlgFixtureApplyMorphismOk :
  applyExactAlgCoeffMorphism exactAlgFixtureCarrierCoeffs exactAlgFixtureCarrier exactAlgFixtureConjunct true ≡
    inj₁ (mkExactAlgCoeffMorphism exactAlgFixtureCarrierCoeffs
            (attachExactAlgCoeff exactAlgFixtureCarrier exactAlgFixtureCoeff)
            (witnessFromCarrierCoeffs exactAlgFixtureCarrierCoeffs) true)
exactAlgFixtureApplyMorphismOk = refl

exactAlgFixtureWitnessPreservesValue :
  wValue (witnessFromCarrierCoeffs exactAlgFixtureCarrierCoeffs) ≡ exactAlgCoeffValue exactAlgFixtureCoeff
exactAlgFixtureWitnessPreservesValue = refl

exactAlgFixtureAttachPreservesExactAlg :
  exactAlgProj (attachExactAlgCoeff exactAlgFixtureCarrier exactAlgFixtureCoeff) ≡ exactAlgFixtureExactAlg
exactAlgFixtureAttachPreservesExactAlg = refl

exactAlgCoeffZeroDenNotAdmitted : evaluateZeroDenominator true ≢ admitted
exactAlgCoeffZeroDenNotAdmitted ()

-- A history move of the coefficient slot and its three admission conditions.
record ExactAlgCoeffsHistoryMove : Set₁ where
  constructor mkExactAlgCoeffsHistoryMove
  field
    prior          : ThermodynamicState
    post           : ThermodynamicState
    gateChecked    : Set
    moveDenNonzero : Set
    provenanceOk   : Set
open ExactAlgCoeffsHistoryMove

admissibleExactAlgCoeffs : ExactAlgCoeffsHistoryMove → Set
admissibleExactAlgCoeffs h = gateChecked h × moveDenNonzero h × provenanceOk h

admissibleExactAlgCoeffs-intro : (h : ExactAlgCoeffsHistoryMove) →
  gateChecked h → moveDenNonzero h → provenanceOk h → admissibleExactAlgCoeffs h
admissibleExactAlgCoeffs-intro h hg hd hp = hg , hd , hp

admitExactAlgCoeffs : ExactAlgCoeffsHistoryMove → Set
admitExactAlgCoeffs = admissibleExactAlgCoeffs
