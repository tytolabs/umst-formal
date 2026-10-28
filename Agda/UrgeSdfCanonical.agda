-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- Twin of Lean/Urge/SdfCanonical.lean: a history action's behaviour is its canonical SDF bytes; byte-equal canonical
-- SDFs are behaviour-equivalent; a history identity pair is admitted only when both actions are canonicalized, their
-- SDFs equal and their content ids agree, each other case a typed refusal (an alias without canonicalization, an
-- invented equivalence, a mismatch). No postulate.

module UrgeSdfCanonical where

open import Data.Bool using (Bool; true; false; not; _∧_; if_then_else_)
open import Data.Nat using (ℕ; _≡ᵇ_)
open import Data.String using (String)
open import Data.String.Properties using (_≟_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Relation.Nullary using (does)
open import Relation.Nullary.Decidable using (dec-true)

record HistoryAction : Set where
  constructor mkHistoryAction
  field
    bytes           : String
    canonicalized   : Bool
    actionContentId : ℕ
open HistoryAction

record HistoryIdentity : Set where
  constructor mkHistoryIdentity
  field
    identity  : HistoryAction
    contentId : ℕ
open HistoryIdentity

record SdfCanonicalWitness : Set where
  constructor mkSdfCanonicalWitness
  field
    wBytes         : String
    wContentId     : ℕ
    wCanonicalized : Bool
open SdfCanonicalWitness

record SdfCanonicalMorphism : Set where
  constructor mkSdfCanonicalMorphism
  field
    morphismFrom       : HistoryIdentity
    toContentId        : ℕ
    morphismWitness    : SdfCanonicalWitness
    excitementSelected : Bool

data BehaviorEquivVerdict : Set where
  equivalent distinct : BehaviorEquivVerdict

data SdfCanonicalRefusal : Set where
  canonicalSdfMismatch : ℕ → ℕ → SdfCanonicalRefusal
  aliasWithoutCanonicalization inventedEquivWithoutCanonical gateRejected : ℕ → SdfCanonicalRefusal
  secondArgmin : SdfCanonicalRefusal

data SdfCanonicalVerdict : Set where
  admitted aliasRefused inventedEquivRefused inadmissible : SdfCanonicalVerdict

canonicalSdf : HistoryAction → String
canonicalSdf a = bytes a

historyContentId : HistoryAction → ℕ
historyContentId a = actionContentId a

canonicalSdfBeq : HistoryAction → HistoryAction → Bool
canonicalSdfBeq l r = does (bytes l ≟ bytes r)

BehaviorEquiv : HistoryAction → HistoryAction → Set
BehaviorEquiv a b = canonicalSdf a ≡ canonicalSdf b

SDFCanonical : (a b : HistoryAction) → canonicalSdf a ≡ canonicalSdf b → BehaviorEquiv a b
SDFCanonical a b h = h

record SdfCanonicalAdmissibilityConjunct : Set where
  constructor mkSdfConjunct
  field
    gateOk                : Bool
    conjunctCanonicalized : Bool
    excitementPreserves   : Bool
open SdfCanonicalAdmissibilityConjunct

sdfCanonicalConjunctAdmits : SdfCanonicalAdmissibilityConjunct → Bool
sdfCanonicalConjunctAdmits c = gateOk c ∧ conjunctCanonicalized c ∧ excitementPreserves c

evaluateAliasWithoutCanonicalization : Bool → SdfCanonicalVerdict
evaluateAliasWithoutCanonicalization aliasOnly = if aliasOnly then aliasRefused else admitted

evaluateInventedEquivWithoutCanonical : Bool → SdfCanonicalVerdict
evaluateInventedEquivWithoutCanonical invented = if invented then inventedEquivRefused else admitted

witnessFromHistoryIdentity : HistoryIdentity → SdfCanonicalWitness
witnessFromHistoryIdentity h = mkSdfCanonicalWitness (canonicalSdf (identity h)) (contentId h) (canonicalized (identity h))

sdfCanonicalTheorem : HistoryAction → HistoryAction → BehaviorEquivVerdict ⊎ SdfCanonicalRefusal
sdfCanonicalTheorem l r =
  if not (canonicalized l) then inj₂ (aliasWithoutCanonicalization 0)
  else if not (canonicalized r) then inj₂ (aliasWithoutCanonicalization 0)
  else if canonicalSdfBeq l r then inj₁ equivalent
  else inj₂ (canonicalSdfMismatch (historyContentId l) (historyContentId r))

admitHistoryIdentityStep : HistoryIdentity → HistoryIdentity → BehaviorEquivVerdict ⊎ SdfCanonicalRefusal →
  SdfCanonicalVerdict ⊎ SdfCanonicalRefusal
admitHistoryIdentityStep l r (inj₂ x) = inj₂ x
admitHistoryIdentityStep l r (inj₁ distinct) =
  inj₂ (canonicalSdfMismatch (historyContentId (identity l)) (historyContentId (identity r)))
admitHistoryIdentityStep l r (inj₁ equivalent) =
  if not (contentId l ≡ᵇ historyContentId (identity l)) then inj₂ (inventedEquivWithoutCanonical (contentId l))
  else if not (contentId r ≡ᵇ historyContentId (identity r)) then inj₂ (inventedEquivWithoutCanonical (contentId r))
  else if not (contentId l ≡ᵇ contentId r) then inj₂ (canonicalSdfMismatch (contentId l) (contentId r))
  else inj₁ admitted

admitHistoryIdentity : HistoryIdentity → HistoryIdentity → SdfCanonicalAdmissibilityConjunct →
  SdfCanonicalVerdict ⊎ SdfCanonicalRefusal
admitHistoryIdentity l r c =
  if not (sdfCanonicalConjunctAdmits c) then inj₂ (gateRejected 0)
  else admitHistoryIdentityStep l r (sdfCanonicalTheorem (identity l) (identity r))

applySdfCanonicalMorphism : HistoryIdentity → ℕ → SdfCanonicalAdmissibilityConjunct → Bool →
  SdfCanonicalMorphism ⊎ SdfCanonicalRefusal
applySdfCanonicalMorphism i to c selected =
  if not (sdfCanonicalConjunctAdmits c) then inj₂ (gateRejected (contentId i))
  else if not (canonicalized (identity i)) then inj₂ (aliasWithoutCanonicalization (contentId i))
  else if not selected then inj₂ (canonicalSdfMismatch (contentId i) to)
  else inj₁ (mkSdfCanonicalMorphism i to (witnessFromHistoryIdentity i) selected)

sdfCanonicalAliasRefused : evaluateAliasWithoutCanonicalization true ≡ aliasRefused
sdfCanonicalAliasRefused = refl

sdfCanonicalAdmittedWhenNotAlias : evaluateAliasWithoutCanonicalization false ≡ admitted
sdfCanonicalAdmittedWhenNotAlias = refl

sdfCanonicalInventedEquivRefused : evaluateInventedEquivWithoutCanonical true ≡ inventedEquivRefused
sdfCanonicalInventedEquivRefused = refl

sdfCanonicalFixtureBytes : String
sdfCanonicalFixtureBytes = "sdf:v1:chair"

sdfCanonicalFixtureContentId : ℕ
sdfCanonicalFixtureContentId = 12007

sdfCanonicalFixtureAction : HistoryAction
sdfCanonicalFixtureAction = mkHistoryAction sdfCanonicalFixtureBytes true sdfCanonicalFixtureContentId

sdfCanonicalFixtureIdentity : HistoryIdentity
sdfCanonicalFixtureIdentity = mkHistoryIdentity sdfCanonicalFixtureAction sdfCanonicalFixtureContentId

sdfCanonicalFixtureIdentitySame : HistoryIdentity
sdfCanonicalFixtureIdentitySame = mkHistoryIdentity sdfCanonicalFixtureAction sdfCanonicalFixtureContentId

sdfCanonicalFixtureConjunct : SdfCanonicalAdmissibilityConjunct
sdfCanonicalFixtureConjunct = mkSdfConjunct true true true

sdfCanonicalFixtureCanonicalSdfId : canonicalSdf sdfCanonicalFixtureAction ≡ sdfCanonicalFixtureBytes
sdfCanonicalFixtureCanonicalSdfId = refl

sdfCanonicalFixtureByteEqualAdmitted :
  admitHistoryIdentity sdfCanonicalFixtureIdentity sdfCanonicalFixtureIdentitySame sdfCanonicalFixtureConjunct ≡ inj₁ admitted
sdfCanonicalFixtureByteEqualAdmitted = refl

sdfCanonicalFixtureApplyMorphismOk :
  applySdfCanonicalMorphism sdfCanonicalFixtureIdentity sdfCanonicalFixtureContentId sdfCanonicalFixtureConjunct true ≡
    inj₁ (mkSdfCanonicalMorphism sdfCanonicalFixtureIdentity sdfCanonicalFixtureContentId
            (witnessFromHistoryIdentity sdfCanonicalFixtureIdentity) true)
sdfCanonicalFixtureApplyMorphismOk = refl

sdfCanonicalFixtureWitnessPreservesBytes : wBytes (witnessFromHistoryIdentity sdfCanonicalFixtureIdentity) ≡ sdfCanonicalFixtureBytes
sdfCanonicalFixtureWitnessPreservesBytes = refl

sdfCanonicalTheoremTautology : (a : HistoryAction) → canonicalized a ≡ true → sdfCanonicalTheorem a a ≡ inj₁ equivalent
sdfCanonicalTheoremTautology (mkHistoryAction b true i) refl with does (b ≟ b) | dec-true (b ≟ b) refl
... | true | refl = refl

sdfCanonicalNamedIdentityTautology :
  SDFCanonical sdfCanonicalFixtureAction sdfCanonicalFixtureAction refl ≡ refl
sdfCanonicalNamedIdentityTautology = refl

sdfCanonicalAliasNotAdmitted : evaluateAliasWithoutCanonicalization true ≢ admitted
sdfCanonicalAliasNotAdmitted ()

sdfCanonicalPositiveRefuseNotSilent : evaluateInventedEquivWithoutCanonical true ≢ admitted
sdfCanonicalPositiveRefuseNotSilent ()

sdfCanonical-namedOnHistoryIdentity : contentId sdfCanonicalFixtureIdentity ≡ sdfCanonicalFixtureContentId
sdfCanonical-namedOnHistoryIdentity = refl
