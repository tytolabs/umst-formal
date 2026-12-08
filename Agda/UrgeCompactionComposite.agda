-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- UMST-Formal: UrgeCompactionComposite.agda
--
-- Twin of Lean/Urge/CompactionComposite.lean and Coq/UrgeCompactionComposite.v:
-- compaction as composite Excitement arrow paying MI and retaining its
-- derivation chain. Checked under --safe.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module UrgeCompactionComposite where

open import Data.Bool using (Bool; true; false; not; _∧_; if_then_else_; T)
open import Data.Unit using (tt)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _<_; _≤_; _≤ᵇ_; _<ᵇ_)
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

miPaid-intro : ∀ m → 0 < miPaidBits m → miRequiredBits m ≤ miPaidBits m → MiPaid m
miPaid-intro _ hp hr = hp , hr

data CompactionCompositeRefusal : Set where
  gitGcTheater deleteOldCommitsTheater semanticSquashWithoutComposite secondArgmin miUnpaid :
    CompactionCompositeRefusal

record CompactionAttempt : Set where
  constructor mkCompactionAttempt
  field
    attemptDeleteOldCommits : Bool
    attemptMi               : MiPaymentWitness
    attemptWitness          : Maybe DerivationChainWitness
    attemptProvenanceIntact : Bool
open CompactionAttempt public

evaluateCompactionAttempt : CompactionAttempt → Bool ⊎ CompactionCompositeRefusal
evaluateCompactionAttempt a =
  if attemptDeleteOldCommits a then inj₂ deleteOldCommitsTheater
  else if not (miPaidBool (attemptMi a)) then inj₂ miUnpaid
  else go (attemptWitness a)
  where
  go : Maybe DerivationChainWitness → Bool ⊎ CompactionCompositeRefusal
  go nothing  = inj₂ semanticSquashWithoutComposite
  go (just w) =
    if retainsChainBool w then
      if attemptProvenanceIntact a then inj₁ true else inj₂ semanticSquashWithoutComposite
    else inj₂ semanticSquashWithoutComposite

gateCompactionMiRefuseDelete : ∀ a → attemptDeleteOldCommits a ≡ true →
  evaluateCompactionAttempt a ≡ inj₂ deleteOldCommitsTheater
gateCompactionMiRefuseDelete (mkCompactionAttempt true _ _ _) refl = refl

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
