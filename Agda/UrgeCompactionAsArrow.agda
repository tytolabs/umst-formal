-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- UMST-Formal: UrgeCompactionAsArrow.agda
--
-- Twin of Lean/Urge/CompactionAsArrow.lean and Coq/UrgeCompactionAsArrow.v:
-- Landauer compaction as a composite Excitement arrow paying MI and
-- retaining its derivation chain. Checked under --safe.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module UrgeCompactionAsArrow where

open import Data.Bool using (Bool; true; false; not; _∧_; if_then_else_; T)
open import Data.Unit using (tt)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _<_; _≤_; _≤ᵇ_; _<ᵇ_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤ᵇ⇒≤; ≤⇒≤ᵇ; <ᵇ⇒<; <⇒<ᵇ)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Function using (_⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)

open import Concrete.Gate using (ThermodynamicState)
open import Chem.KleisliInteract using (KleisliArrow; kleisli-compose)
open import UrgeAdmitKleisli using (kleisli-compose-assoc-at)

record DerivationChainWitness : Set where
  constructor mkDerivationChainWitness
  field derivationChain : List ℕ
open DerivationChainWitness public

RetainsChain : DerivationChainWitness → Set
RetainsChain w = derivationChain w ≢ []

retainsChainBool : DerivationChainWitness → Bool
retainsChainBool (mkDerivationChainWitness [])      = false
retainsChainBool (mkDerivationChainWitness (_ ∷ _)) = true

retainsChainBool-true-iff : ∀ w → retainsChainBool w ≡ true ⇔ RetainsChain w
retainsChainBool-true-iff (mkDerivationChainWitness []) =
  mk⇔ (λ ()) (λ h → ⊥-elim (h refl))
retainsChainBool-true-iff (mkDerivationChainWitness (_ ∷ _)) =
  mk⇔ (λ _ ()) (λ _ → refl)

record MiPaymentWitness : Set where
  constructor mkMiPaymentWitness
  field
    miRequiredBits : ℕ
    miPaidBits     : ℕ
open MiPaymentWitness public

MiPaid : MiPaymentWitness → Set
MiPaid m = (0 < miPaidBits m) × (miRequiredBits m ≤ miPaidBits m)

miPaidBool : MiPaymentWitness → Bool
miPaidBool m = (0 <ᵇ miPaidBits m) ∧ (miRequiredBits m ≤ᵇ miPaidBits m)

private
  ≡⇒T : ∀ {b} → b ≡ true → T b
  ≡⇒T refl = tt

  T⇒≡ : ∀ {b} → T b → b ≡ true
  T⇒≡ {true} _ = refl

miPaidBool-true-iff : ∀ m → miPaidBool m ≡ true ⇔ MiPaid m
miPaidBool-true-iff (mkMiPaymentWitness req paid) = mk⇔ fwd bwd
  where
  fwd : (0 <ᵇ paid) ∧ (req ≤ᵇ paid) ≡ true → (0 < paid) × (req ≤ paid)
  fwd h with 0 <ᵇ paid in e1 | req ≤ᵇ paid in e2
  ... | true  | true  = <ᵇ⇒< 0 paid (≡⇒T e1) , ≤ᵇ⇒≤ req paid (≡⇒T e2)
  ... | true  | false with () ← h
  ... | false | _     with () ← h

  bwd : (0 < paid) × (req ≤ paid) → (0 <ᵇ paid) ∧ (req ≤ᵇ paid) ≡ true
  bwd (hp , hr) rewrite T⇒≡ (<⇒<ᵇ hp) | T⇒≡ (≤⇒≤ᵇ hr) = refl

record CompactionArrow : Set where
  constructor mkCompactionArrow
  field
    compositeId                 : ℕ
    compositeWitness            : DerivationChainWitness
    compositeSourceCommit       : ℕ
    compositeExcitementSelected : Bool

data CompactionVerdict : Set where
  accept reject : CompactionVerdict

data CompactionAsArrowRefuse : Set where
  deleteOldCommitsTheater miUnpaid secondArgmin missingDerivationWitness : CompactionAsArrowRefuse

record CompactionAttempt : Set where
  constructor mkCompactionAttempt
  field
    attemptDeleteOldCommits   : Bool
    attemptMi                 : MiPaymentWitness
    attemptWitness            : Maybe DerivationChainWitness
    attemptProvenanceIntact   : Bool
    attemptExcitementSelected : Bool
open CompactionAttempt public

compactionArrowFromChain : ℕ → List ℕ → ℕ → Bool → CompactionArrow ⊎ CompactionAsArrowRefuse
compactionArrowFromChain _   []        _   _   = inj₂ missingDerivationWitness
compactionArrowFromChain cid (x ∷ xs) src exc =
  inj₁ (mkCompactionArrow cid (mkDerivationChainWitness (x ∷ xs)) src exc)

evaluateCompactionAttempt : CompactionAttempt → CompactionVerdict
evaluateCompactionAttempt a =
  if attemptDeleteOldCommits a then reject
  else if not (miPaidBool (attemptMi a)) then reject
  else go (attemptWitness a)
  where
  go : Maybe DerivationChainWitness → CompactionVerdict
  go nothing  = reject
  go (just w) =
    if retainsChainBool w then
      if attemptProvenanceIntact a then
        if attemptExcitementSelected a then accept else reject
      else reject
    else reject

evaluateCompactionAttemptRefuse : CompactionAttempt → CompactionVerdict ⊎ CompactionAsArrowRefuse
evaluateCompactionAttemptRefuse a =
  if attemptDeleteOldCommits a then inj₂ deleteOldCommitsTheater
  else if not (miPaidBool (attemptMi a)) then inj₂ miUnpaid
  else go (attemptWitness a)
  where
  go : Maybe DerivationChainWitness → CompactionVerdict ⊎ CompactionAsArrowRefuse
  go nothing  = inj₂ missingDerivationWitness
  go (just w) =
    if retainsChainBool w then
      if attemptProvenanceIntact a then
        if attemptExcitementSelected a then inj₁ accept else inj₂ missingDerivationWitness
      else inj₂ missingDerivationWitness
    else inj₂ missingDerivationWitness

evaluateCompactionAttemptRefuse-agrees : ∀ a →
  (evaluateCompactionAttemptRefuse a ≡ inj₁ accept → evaluateCompactionAttempt a ≡ accept) ×
  (∀ r → evaluateCompactionAttemptRefuse a ≡ inj₂ r → evaluateCompactionAttempt a ≡ reject)
evaluateCompactionAttemptRefuse-agrees (mkCompactionAttempt true  _  _        _     _) =
  (λ ()) , (λ _ _ → refl)
evaluateCompactionAttemptRefuse-agrees (mkCompactionAttempt false mi wit prov exc) with miPaidBool mi
... | false = (λ ()) , (λ _ _ → refl)
... | true  with wit
...   | nothing = (λ ()) , (λ _ _ → refl)
...   | just w  with retainsChainBool w
...     | false = (λ ()) , (λ _ _ → refl)
...     | true  with prov | exc
...       | true  | true  = (λ _ → refl) , (λ _ ())
...       | true  | false = (λ ()) , (λ _ _ → refl)
...       | false | _     = (λ ()) , (λ _ _ → refl)

miPaymentFromLandauerBits : ℕ → MiPaymentWitness
miPaymentFromLandauerBits n = mkMiPaymentWitness n n

landauerBridgeMiPaidWhenNonzero : ∀ n → 0 < n → miPaidBool (miPaymentFromLandauerBits n) ≡ true
landauerBridgeMiPaidWhenNonzero zero ()
landauerBridgeMiPaidWhenNonzero (suc k) _ rewrite T⇒≡ (≤⇒≤ᵇ (≤-refl {suc k})) = refl

compactionCompose : KleisliArrow → KleisliArrow → KleisliArrow
compactionCompose = kleisli-compose

compactionComposeAssocInherited : ∀ (f g h : KleisliArrow) (s : ThermodynamicState) →
  compactionCompose (compactionCompose f g) h s ≡ compactionCompose f (compactionCompose g h) s
compactionComposeAssocInherited = kleisli-compose-assoc-at

fixtureMiPaid : MiPaymentWitness
fixtureMiPaid = mkMiPaymentWitness 2 4

fixtureWitness : DerivationChainWitness
fixtureWitness = mkDerivationChainWitness (1 ∷ 2 ∷ 3 ∷ [])

fixtureAdmissible : CompactionAttempt
fixtureAdmissible = mkCompactionAttempt false fixtureMiPaid (just fixtureWitness) true true

fixtureDeleteOldCommits : CompactionAttempt
fixtureDeleteOldCommits = mkCompactionAttempt true fixtureMiPaid (just fixtureWitness) true true

fixtureMiUnpaid : CompactionAttempt
fixtureMiUnpaid = mkCompactionAttempt false (mkMiPaymentWitness 2 0) (just fixtureWitness) true true

fixtureAdmissibleAccept : evaluateCompactionAttempt fixtureAdmissible ≡ accept
fixtureAdmissibleAccept = refl

fixtureDeleteOldCommitsReject : evaluateCompactionAttempt fixtureDeleteOldCommits ≡ reject
fixtureDeleteOldCommitsReject = refl

fixtureMiUnpaidReject : evaluateCompactionAttempt fixtureMiUnpaid ≡ reject
fixtureMiUnpaidReject = refl

fixtureArrowFromChainOk :
  compactionArrowFromChain 42 (1 ∷ 2 ∷ []) 7 true ≡
    inj₁ (mkCompactionArrow 42 (mkDerivationChainWitness (1 ∷ 2 ∷ [])) 7 true)
fixtureArrowFromChainOk = refl

fixtureArrowFromEmptyChainRefused :
  compactionArrowFromChain 1 [] 0 true ≡ inj₂ missingDerivationWitness
fixtureArrowFromEmptyChainRefused = refl

positiveRefuseNotSilent : evaluateCompactionAttempt fixtureDeleteOldCommits ≢ accept
positiveRefuseNotSilent ()

deleteOldCommitsRefused : ∀ a → attemptDeleteOldCommits a ≡ true →
  evaluateCompactionAttemptRefuse a ≡ inj₂ deleteOldCommitsTheater
deleteOldCommitsRefused (mkCompactionAttempt true _ _ _ _) refl = refl
