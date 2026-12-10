-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- UMST-Formal — UrgeLatencyBudget (Agda --safe twin, all 19 declarations).

{-# OPTIONS --safe #-}

module UrgeLatencyBudget where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

_&&_ : Bool → Bool → Bool
true  && b = b
false && _ = false

notB : Bool → Bool
notB true  = false
notB false = true

_≤ᵇ_ : Nat → Nat → Bool
zero  ≤ᵇ _     = true
suc _ ≤ᵇ zero  = false
suc m ≤ᵇ suc n = m ≤ᵇ n

if_then_else_ : ∀ {A : Set} → Bool → A → A → A
if true  then x else _ = x
if false then _ else y = y

interactiveBudgetMs : Nat
interactiveBudgetMs = 16

localCommitBudgetMs : Nat
localCommitBudgetMs = 100

mergeRecoveryBudgetMs : Nat
mergeRecoveryBudgetMs = 1000

backgroundBudgetMs : Nat
backgroundBudgetMs = 10000

data LatencyBudgetTier : Set where
  interactive   : LatencyBudgetTier
  localCommit   : LatencyBudgetTier
  mergeRecovery : LatencyBudgetTier
  background    : LatencyBudgetTier

latencyTierBudgetMs : LatencyBudgetTier → Nat
latencyTierBudgetMs interactive   = interactiveBudgetMs
latencyTierBudgetMs localCommit   = localCommitBudgetMs
latencyTierBudgetMs mergeRecovery = mergeRecoveryBudgetMs
latencyTierBudgetMs background    = backgroundBudgetMs

-- 1..4: tier budget ceilings
latencyTier-interactive-budget : latencyTierBudgetMs interactive ≡ interactiveBudgetMs
latencyTier-interactive-budget = refl

latencyTier-localCommit-budget : latencyTierBudgetMs localCommit ≡ localCommitBudgetMs
latencyTier-localCommit-budget = refl

latencyTier-mergeRecovery-budget : latencyTierBudgetMs mergeRecovery ≡ mergeRecoveryBudgetMs
latencyTier-mergeRecovery-budget = refl

latencyTier-background-budget : latencyTierBudgetMs background ≡ backgroundBudgetMs
latencyTier-background-budget = refl

record LatencyBudgetCandidate : Set where
  constructor mkCand
  field
    tier               : LatencyBudgetTier
    surrogateMs        : Nat
    claimsWallClockSla : Bool
    claimsPhysicsGreen : Bool

record LatencyBudgetWitness : Set where
  constructor mkWit
  field
    tier           : LatencyBudgetTier
    budgetMs       : Nat
    surrogateMs    : Nat
    typedPredicate : Bool

record LatencyBudgetMorphismWitness : Set where
  constructor mkMorphWit
  field
    tier           : LatencyBudgetTier
    budgetMs       : Nat
    surrogateMs    : Nat
    typedPredicate : Bool

record LatencyBudgetMorphism : Set where
  constructor mkMorph
  field
    morphismFrom       : LatencyBudgetCandidate
    witness            : LatencyBudgetMorphismWitness
    excitementSelected : Bool

data LatencyBudgetRefusal : Set where
  budgetExceeded               : Nat → Nat → LatencyBudgetRefusal
  wallClockSlaTheater          : LatencyBudgetRefusal
  physicsGreenInvent           : LatencyBudgetRefusal
  unboundedLatencyRatioTheater : LatencyBudgetRefusal
  gateRejected                 : Nat → LatencyBudgetRefusal

data LatencyBudgetVerdict : Set where
  admitOk             : LatencyBudgetVerdict
  wallClockSlaRefused : LatencyBudgetVerdict
  physicsGreenRefused : LatencyBudgetVerdict
  ratioTheaterRefused : LatencyBudgetVerdict
  inadmissible        : LatencyBudgetVerdict

record LatencyAdmissibilityConjunct : Set where
  constructor mkConj
  field
    gateOk              : Bool
    typedPredicate      : Bool
    excitementPreserves : Bool

latencyConjunctAdmits : LatencyAdmissibilityConjunct → Bool
latencyConjunctAdmits c =
  (LatencyAdmissibilityConjunct.gateOk c && LatencyAdmissibilityConjunct.typedPredicate c)
  && LatencyAdmissibilityConjunct.excitementPreserves c

latencyBudgetAdmitPred : LatencyBudgetCandidate → Bool
latencyBudgetAdmitPred c with LatencyBudgetCandidate.claimsWallClockSla c | LatencyBudgetCandidate.claimsPhysicsGreen c
... | true  | _     = false
... | false | true  = false
... | false | false = LatencyBudgetCandidate.surrogateMs c ≤ᵇ latencyTierBudgetMs (LatencyBudgetCandidate.tier c)

evaluateWallClockSlaOperation : Bool → LatencyBudgetVerdict
evaluateWallClockSlaOperation true  = wallClockSlaRefused
evaluateWallClockSlaOperation false = admitOk

evaluateLatencyBudgetAdmit : LatencyBudgetCandidate → LatencyBudgetWitness ⊎ LatencyBudgetRefusal
evaluateLatencyBudgetAdmit c =
  if LatencyBudgetCandidate.claimsPhysicsGreen c then
    inr physicsGreenInvent
  else if LatencyBudgetCandidate.claimsWallClockSla c then
    inr wallClockSlaTheater
  else
    let b = latencyTierBudgetMs (LatencyBudgetCandidate.tier c)
        s = LatencyBudgetCandidate.surrogateMs c
    in if (s ≤ᵇ b) then inl (mkWit (LatencyBudgetCandidate.tier c) b s true)
       else inr (budgetExceeded s b)

witnessFromCandidate : LatencyBudgetCandidate → LatencyBudgetWitness → LatencyBudgetMorphismWitness
witnessFromCandidate _ w =
  mkMorphWit (LatencyBudgetWitness.tier w) (LatencyBudgetWitness.budgetMs w)
             (LatencyBudgetWitness.surrogateMs w) (LatencyBudgetWitness.typedPredicate w)

applyLatencyBudgetMorphismAdmitted :
  LatencyBudgetCandidate → Bool → LatencyBudgetWitness → LatencyBudgetMorphism
applyLatencyBudgetMorphismAdmitted c ex w = mkMorph c (witnessFromCandidate c w) ex

applyLatencyBudgetMorphism :
  LatencyBudgetCandidate → LatencyAdmissibilityConjunct → Bool →
  LatencyBudgetMorphism ⊎ LatencyBudgetRefusal
applyLatencyBudgetMorphism c conj ex =
  if notB (latencyConjunctAdmits conj) then
    inr (gateRejected (LatencyBudgetCandidate.surrogateMs c))
  else if notB (LatencyAdmissibilityConjunct.typedPredicate conj) then
    inr wallClockSlaTheater
  else if notB ex then
    inr (budgetExceeded (LatencyBudgetCandidate.surrogateMs c)
                        (latencyTierBudgetMs (LatencyBudgetCandidate.tier c)))
  else caseEval (evaluateLatencyBudgetAdmit c)
  where
    caseEval : LatencyBudgetWitness ⊎ LatencyBudgetRefusal → LatencyBudgetMorphism ⊎ LatencyBudgetRefusal
    caseEval (inl w) = inl (applyLatencyBudgetMorphismAdmitted c ex w)
    caseEval (inr r) = inr r

budgetWitnessFor : LatencyBudgetTier → LatencyBudgetWitness
budgetWitnessFor t = mkWit t (latencyTierBudgetMs t) 0 true

-- 5..6: budgetWitnessFor
budgetWitnessFor-typed : ∀ t → LatencyBudgetWitness.typedPredicate (budgetWitnessFor t) ≡ true
budgetWitnessFor-typed _ = refl

budgetWitnessFor-budget : ∀ t → LatencyBudgetWitness.budgetMs (budgetWitnessFor t) ≡ latencyTierBudgetMs t
budgetWitnessFor-budget _ = refl

checkTypedBudget : LatencyBudgetTier → Nat → LatencyBudgetWitness ⊎ LatencyBudgetRefusal
checkTypedBudget t s = evaluateLatencyBudgetAdmit (mkCand t s false false)

-- 7..8: checkTypedBudget ok & exceeded
checkTypedBudget-ok :
  ∀ t s → (s ≤ᵇ latencyTierBudgetMs t) ≡ true →
  checkTypedBudget t s ≡ inl (mkWit t (latencyTierBudgetMs t) s true)
checkTypedBudget-ok t s h with (s ≤ᵇ latencyTierBudgetMs t)
... | true = refl

checkTypedBudget-exceeded :
  ∀ t s → (s ≤ᵇ latencyTierBudgetMs t) ≡ false →
  checkTypedBudget t s ≡ inr (budgetExceeded s (latencyTierBudgetMs t))
checkTypedBudget-exceeded t s h with (s ≤ᵇ latencyTierBudgetMs t)
... | false = refl

-- 9..10: wall clock SLA verdict
evaluate-wall-clock-sla-refused : evaluateWallClockSlaOperation true ≡ wallClockSlaRefused
evaluate-wall-clock-sla-refused = refl

evaluate-wall-clock-sla-ok : evaluateWallClockSlaOperation false ≡ admitOk
evaluate-wall-clock-sla-ok = refl

-- 11: admissibleLatencyBudget (def_prop)
record LatencyHistoryMove : Set₁ where
  constructor mkMove
  field
    gateChecked    : Set
    typedPredicate : Set
    excitementOk   : Set

admissibleLatencyBudget : LatencyHistoryMove → Set
admissibleLatencyBudget h =
  LatencyHistoryMove.gateChecked h ×
  (LatencyHistoryMove.typedPredicate h × LatencyHistoryMove.excitementOk h)

-- 12..19: fixtures & positive refusal
latencyFixtureInteractiveCandidate : LatencyBudgetCandidate
latencyFixtureInteractiveCandidate = mkCand interactive 10 false false

latencyFixtureLocalCommitCandidate : LatencyBudgetCandidate
latencyFixtureLocalCommitCandidate = mkCand localCommit 80 false false

latencyFixtureOverBudgetCandidate : LatencyBudgetCandidate
latencyFixtureOverBudgetCandidate = mkCand localCommit (localCommitBudgetMs + 1) false false

latencyFixtureWallClockCandidate : LatencyBudgetCandidate
latencyFixtureWallClockCandidate = mkCand localCommit 50 true false

latencyFixtureConjunct : LatencyAdmissibilityConjunct
latencyFixtureConjunct = mkConj true true true

latencyFixture-interactive-admits :
  evaluateLatencyBudgetAdmit latencyFixtureInteractiveCandidate
  ≡ inl (mkWit interactive interactiveBudgetMs 10 true)
latencyFixture-interactive-admits = refl

latencyFixture-localCommit-admits :
  evaluateLatencyBudgetAdmit latencyFixtureLocalCommitCandidate
  ≡ inl (mkWit localCommit localCommitBudgetMs 80 true)
latencyFixture-localCommit-admits = refl

latencyFixture-over-budget-refused :
  evaluateLatencyBudgetAdmit latencyFixtureOverBudgetCandidate
  ≡ inr (budgetExceeded (localCommitBudgetMs + 1) localCommitBudgetMs)
latencyFixture-over-budget-refused = refl

latencyFixture-wall-clock-refused :
  evaluateLatencyBudgetAdmit latencyFixtureWallClockCandidate
  ≡ inr wallClockSlaTheater
latencyFixture-wall-clock-refused = refl

latencyFixture-apply-morphism-ok :
  applyLatencyBudgetMorphism latencyFixtureLocalCommitCandidate latencyFixtureConjunct true
  ≡ inl (applyLatencyBudgetMorphismAdmitted latencyFixtureLocalCommitCandidate true
           (mkWit localCommit localCommitBudgetMs 80 true))
latencyFixture-apply-morphism-ok = refl

latencyFixture-admit-pred-within-tier :
  latencyBudgetAdmitPred latencyFixtureLocalCommitCandidate ≡ true
latencyFixture-admit-pred-within-tier = refl

latencyFixture-admit-pred-wall-clock-false :
  latencyBudgetAdmitPred latencyFixtureWallClockCandidate ≡ false
latencyFixture-admit-pred-wall-clock-false = refl

latency-budget-positive-refuse-not-silent : ¬ (evaluateWallClockSlaOperation true ≡ admitOk)
latency-budget-positive-refuse-not-silent ()
