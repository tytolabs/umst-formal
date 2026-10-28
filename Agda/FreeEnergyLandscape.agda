-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- UMST-Formal: FreeEnergyLandscape.agda
--
-- Twin of Lean/FreeEnergyLandscape.lean and Coq/FreeEnergyLandscape.v: the category of free-energy landscapes over
-- one environment. A landscape is its free energy above the environment's reference, in quanta of k_B T; a morphism
-- carries work, information (nats) and dissipation with the balance F_a + W + I = F_b + D, the one inequality
-- ΔF ≤ W_in + k_B T · I of OneInequalitySecondLaw. Composition adds costs, identities cost nothing, the tensor is
-- symmetric monoidal; categories of matter are predicates and dual pairs are related by the opposite morphism.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module FreeEnergyLandscape where

open import Data.Nat as N using (ℕ; zero; suc; _∸_)
import Data.Nat.Properties as NP
import Data.Nat.Solver as NS
open import Data.Product using (_×_; _,_; ∃-syntax)
open import Data.Empty using (⊥)
open import Data.Rational as Q using (ℚ; 0ℚ; 1ℚ; NonNegative)
import Data.Rational.Properties as QP
open import Data.Rational.Solver as QS using ()
open import Function using (_⇔_; mk⇔; Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂; module ≡-Reasoning)

open import OneInequalitySecondLaw using (Step; oneInequality)


-- The environment: k_B T of its bath and the reference potential.
record Environment : Set where
  field
    kBT       : ℚ
    reference : ℕ

-- A free-energy landscape: its free energy above the reference, in quanta of k_B T.
record Landscape : Set where
  constructor mkLandscape
  field free : ℕ

open Landscape

-- An admissible morphism a → b: the balance F_a + W + I = F_b + D.
record Hom (a b : Landscape) : Set where
  constructor mkHom
  field
    work        : ℕ
    info        : ℕ
    dissipation : ℕ
    balance     : free a N.+ work N.+ info ≡ free b N.+ dissipation

open Hom

-- Two morphisms of the same cost are equal (the balance is a proposition on ℕ).
hom-ext : ∀ {a b} (f g : Hom a b) → work f ≡ work g → info f ≡ info g → dissipation f ≡ dissipation g → f ≡ g
hom-ext (mkHom w i d p) (mkHom .w .i .d q) refl refl refl = cong (mkHom w i d) (NP.≡-irrelevant p q)

-- ℕ into ℚ by repeated addition of one.
ι : ℕ → ℚ
ι zero    = 0ℚ
ι (suc n) = 1ℚ Q.+ ι n

ι-+ : ∀ m n → ι (m N.+ n) ≡ ι m Q.+ ι n
ι-+ zero    n = sym (QP.+-identityˡ (ι n))
ι-+ (suc m) n = trans (cong (1ℚ Q.+_) (ι-+ m n)) (sym (QP.+-assoc 1ℚ (ι m) (ι n)))

ι-nonneg : ∀ n → 0ℚ Q.≤ ι n
ι-nonneg zero    = QP.≤-refl
ι-nonneg (suc n) = subst (Q._≤ 1ℚ Q.+ ι n) (QP.+-identityˡ 0ℚ) (QP.+-mono-≤ (QP.nonNegative⁻¹ 1ℚ) (ι-nonneg n))

-- The one-inequality step of a morphism at k_B T = k.
toStep : ℚ → ∀ {a b} → Hom a b → Step
toStep k {a} {b} h = record
  { kBT = k ; deltaF = k Q.* (ι (free b) Q.- ι (free a)) ; wIn = k Q.* ι (work h) ; infoI = ι (info h) }

-- Every morphism is an instance of the one inequality of the SecondLaw predicate.
hom-oneInequality : ∀ k .{{_ : NonNegative k}} {a b} (h : Hom a b) → oneInequality (toStep k h)
hom-oneInequality k {a} {b} h = subst (k Q.* (B Q.- A) Q.≤_) (sym eq) (subst (Q._≤ X Q.+ k Q.* D) (QP.+-identityʳ X) step)
  where
  open QS.+-*-Solver
  A = ι (free a); B = ι (free b); W = ι (work h); I = ι (info h); D = ι (dissipation h)
  X = k Q.* (B Q.- A)
  bal : A Q.+ W Q.+ I ≡ B Q.+ D
  bal = trans (sym (trans (ι-+ (free a N.+ work h) (info h)) (cong (Q._+ I) (ι-+ (free a) (work h)))))
              (trans (cong ι (balance h)) (ι-+ (free b) (dissipation h)))
  kD≥0 : 0ℚ Q.≤ k Q.* D
  kD≥0 = subst (Q._≤ k Q.* D) (QP.*-zeroʳ k) (QP.*-monoˡ-≤-nonNeg k (ι-nonneg (dissipation h)))
  step : X Q.+ 0ℚ Q.≤ X Q.+ k Q.* D
  step = QP.+-mono-≤ (QP.≤-refl {X}) kD≥0
  eq : k Q.* W Q.+ k Q.* I ≡ X Q.+ k Q.* D
  eq = begin
    k Q.* W Q.+ k Q.* I                 ≡⟨ solve 4 (λ k a w i → k :* w :+ k :* i := k :* ((a :+ w :+ i) :- a)) refl k A W I ⟩
    k Q.* ((A Q.+ W Q.+ I) Q.- A)       ≡⟨ cong (λ z → k Q.* (z Q.- A)) bal ⟩
    k Q.* ((B Q.+ D) Q.- A)             ≡⟨ solve 4 (λ k a b d → k :* ((b :+ d) :- a) := k :* (b :- a) :+ k :* d) refl k A B D ⟩
    X Q.+ k Q.* D                       ∎
    where open ≡-Reasoning

-- A morphism of given work and information exists exactly when the free energy rises by at most W + I.
admissible-iff : ∀ a b w i → (∃[ h ] (work {a} {b} h ≡ w × info h ≡ i)) ⇔ (free b N.≤ free a N.+ w N.+ i)
admissible-iff a b w i = mk⇔ to from
  where
  to : ∃[ h ] (work {a} {b} h ≡ w × info h ≡ i) → free b N.≤ free a N.+ w N.+ i
  to (h , refl , refl) = subst (free b N.≤_) (sym (balance h)) (NP.m≤m+n (free b) (dissipation h))
  from : free b N.≤ free a N.+ w N.+ i → ∃[ h ] (work {a} {b} h ≡ w × info h ≡ i)
  from le = mkHom w i (free a N.+ w N.+ i ∸ free b) (sym (NP.m+[n∸m]≡n le)) , refl , refl

-- A morphism that raises the free energy with no work and no information is refused.
hom-uphill-refused : ∀ a n (h : Hom a (mkLandscape (free a N.+ 1 N.+ n))) → work h ≡ 0 → info h ≡ 0 → ⊥
hom-uphill-refused a n (mkHom .0 .0 d p) refl refl = NP.m≢1+m+n (free a) (trans lhs (trans p rhs))
  where
  open NS.+-*-Solver
  lhs : free a ≡ free a N.+ 0 N.+ 0
  lhs = solve 1 (λ x → x := x :+ con 0 :+ con 0) refl (free a)
  rhs : free a N.+ 1 N.+ n N.+ d ≡ suc (free a N.+ (n N.+ d))
  rhs = solve 3 (λ x m e → x :+ con 1 :+ m :+ e := con 1 :+ (x :+ (m :+ e))) refl (free a) n d

-- The identity: no work, no information, no dissipation.
idHom : ∀ a → Hom a a
idHom a = mkHom 0 0 0 (NP.+-identityʳ (free a N.+ 0))

-- Composition (the chaining lemma): costs add.
compose : ∀ {a b c} → Hom a b → Hom b c → Hom a c
compose {a} {b} {c} (mkHom w₁ i₁ d₁ h₁) (mkHom w₂ i₂ d₂ h₂) = mkHom (w₁ N.+ w₂) (i₁ N.+ i₂) (d₁ N.+ d₂) bal
  where
  open ≡-Reasoning
  open NS.+-*-Solver
  bal : free a N.+ (w₁ N.+ w₂) N.+ (i₁ N.+ i₂) ≡ free c N.+ (d₁ N.+ d₂)
  bal = begin
    free a N.+ (w₁ N.+ w₂) N.+ (i₁ N.+ i₂)     ≡⟨ solve 5 (λ x p q r s → x :+ (p :+ q) :+ (r :+ s) := (x :+ p :+ r) :+ (q :+ s)) refl (free a) w₁ w₂ i₁ i₂ ⟩
    (free a N.+ w₁ N.+ i₁) N.+ (w₂ N.+ i₂)     ≡⟨ cong (N._+ (w₂ N.+ i₂)) h₁ ⟩
    (free b N.+ d₁) N.+ (w₂ N.+ i₂)            ≡⟨ solve 4 (λ y e q s → (y :+ e) :+ (q :+ s) := (y :+ q :+ s) :+ e) refl (free b) d₁ w₂ i₂ ⟩
    (free b N.+ w₂ N.+ i₂) N.+ d₁              ≡⟨ cong (N._+ d₁) h₂ ⟩
    (free c N.+ d₂) N.+ d₁                     ≡⟨ solve 3 (λ z f e → (z :+ f) :+ e := z :+ (e :+ f)) refl (free c) d₂ d₁ ⟩
    free c N.+ (d₁ N.+ d₂)                     ∎

-- Left identity of composition.
comp-id-left : ∀ {a b} (f : Hom a b) → compose (idHom a) f ≡ f
comp-id-left f@(mkHom _ _ _ _) = hom-ext _ f refl refl refl

-- Right identity of composition.
comp-id-right : ∀ {a b} (f : Hom a b) → compose f (idHom b) ≡ f
comp-id-right f@(mkHom w i d _) = hom-ext _ f (NP.+-identityʳ w) (NP.+-identityʳ i) (NP.+-identityʳ d)

-- Associativity of composition.
comp-assoc : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d) → compose (compose f g) h ≡ compose f (compose g h)
comp-assoc f@(mkHom w₁ i₁ d₁ _) g@(mkHom w₂ i₂ d₂ _) h@(mkHom w₃ i₃ d₃ _) =
  hom-ext _ _ (NP.+-assoc w₁ w₂ w₃) (NP.+-assoc i₁ i₂ i₃) (NP.+-assoc d₁ d₂ d₃)

-- The tensor of landscapes: side by side, free energies add.
tensor : Landscape → Landscape → Landscape
tensor a b = mkLandscape (free a N.+ free b)

-- The trivial system, unit of the tensor.
unit : Landscape
unit = mkLandscape 0

-- The tensor of morphisms: costs add; admissible morphisms are closed under the tensor.
tensorHom : ∀ {a b a′ b′} → Hom a b → Hom a′ b′ → Hom (tensor a a′) (tensor b b′)
tensorHom {a} {b} {a′} {b′} (mkHom w i d h) (mkHom w′ i′ d′ h′) = mkHom (w N.+ w′) (i N.+ i′) (d N.+ d′) bal
  where
  open ≡-Reasoning
  open NS.+-*-Solver
  bal : free a N.+ free a′ N.+ (w N.+ w′) N.+ (i N.+ i′) ≡ free b N.+ free b′ N.+ (d N.+ d′)
  bal = begin
    free a N.+ free a′ N.+ (w N.+ w′) N.+ (i N.+ i′)
      ≡⟨ solve 6 (λ x x′ p p′ r r′ → x :+ x′ :+ (p :+ p′) :+ (r :+ r′) := (x :+ p :+ r) :+ (x′ :+ p′ :+ r′)) refl (free a) (free a′) w w′ i i′ ⟩
    (free a N.+ w N.+ i) N.+ (free a′ N.+ w′ N.+ i′)  ≡⟨ cong₂ N._+_ h h′ ⟩
    (free b N.+ d) N.+ (free b′ N.+ d′)
      ≡⟨ solve 4 (λ y e y′ e′ → (y :+ e) :+ (y′ :+ e′) := y :+ y′ :+ (e :+ e′)) refl (free b) d (free b′) d′ ⟩
    free b N.+ free b′ N.+ (d N.+ d′)  ∎

-- The trivial system is a left unit of the tensor.
tensor-unit-left : ∀ a → tensor unit a ≡ a
tensor-unit-left a = refl

-- The trivial system is a right unit of the tensor.
tensor-unit-right : ∀ a → tensor a unit ≡ a
tensor-unit-right (mkLandscape x) = cong mkLandscape (NP.+-identityʳ x)

-- The tensor is associative.
tensor-assoc : ∀ a b c → tensor (tensor a b) c ≡ tensor a (tensor b c)
tensor-assoc a b c = cong mkLandscape (NP.+-assoc (free a) (free b) (free c))

-- The tensor is symmetric.
tensor-symm : ∀ a b → tensor a b ≡ tensor b a
tensor-symm a b = cong mkLandscape (NP.+-comm (free a) (free b))

-- A store: a morphism that releases free energy with no work and no information.
isStore : ∀ {a b} → Hom a b → Set
isStore {a} {b} h = work h ≡ 0 × info h ≡ 0 × free b N.< free a

-- A trigger: a morphism that raises the free energy, paid by work or information.
isTrigger : ∀ {a b} → Hom a b → Set
isTrigger {a} {b} _ = free a N.< free b

-- An engine: a cycle (equal free energies) driven by information.
isEngine : ∀ {a b} → Hom a b → Set
isEngine {a} {b} h = free a ≡ free b × 0 N.< info h

-- A heat pump: a cycle (equal free energies) driven by work.
isHeatPump : ∀ {a b} → Hom a b → Set
isHeatPump {a} {b} h = free a ≡ free b × 0 N.< work h

-- A catalyst c: a morphism on c ⊗ x that is the tensor of the identity on c with a morphism on x.
isCatalyst : ∀ c {x y} → Hom (tensor c x) (tensor c y) → Set
isCatalyst c {x} {y} h = ∃[ m ] (h ≡ tensorHom (idHom c) m)

-- Dual pair (store and trigger, the opposite morphism): the way back up pays the released free energy.
store-trigger-dual : ∀ {a b} (g : Hom b a) → free b N.+ work g N.+ info g ≡ free a N.+ dissipation g
store-trigger-dual g = balance g

-- Hysteresis: around a closed loop the input is dissipated exactly, W + I = D.
loop-dissipates-input : ∀ {a b} (f : Hom a b) (g : Hom b a) →
  work (compose f g) N.+ info (compose f g) ≡ dissipation (compose f g)
loop-dissipates-input {a} f g =
  NP.+-cancelˡ-≡ (free a) _ _ (trans (sym (NP.+-assoc (free a) (work fg) (info fg))) (balance fg))
  where fg = compose f g

-- A positive semidefinite two-form [[a, c], [c, b]] on naturals: 2·c·x·y ≤ a·x² + b·y² at every (x, y).
PSD : ℕ → ℕ → ℕ → Set
PSD a b c = ∀ x y → x N.* (y N.* (c N.+ c)) N.≤ a N.* (x N.* x) N.+ b N.* (y N.* y)

-- Transducer bound (S11): a positive semidefinite two-form bounds its cross coefficient, c² ≤ a·b.
transducer-bound : ∀ a b c → PSD a b c → c N.* c N.≤ a N.* b
transducer-bound zero b zero _ = N.z≤n
transducer-bound zero b (suc c′) h = ⊥-elim (NP.<-irrefl refl (NP.≤-trans low (subst (suc b N.* (1 N.* (suc c′ N.+ suc c′)) N.≤_) (NP.*-identityʳ b) (h (suc b) 1))))
  where
  open import Data.Empty using (⊥-elim)
  low : suc b N.≤ suc b N.* (1 N.* (suc c′ N.+ suc c′))
  low = NP.m≤m*n (suc b) (1 N.* (suc c′ N.+ suc c′))
transducer-bound (suc a′) b c h = NP.*-cancelˡ-≤ A (NP.+-cancelˡ-≤ P P Q step)
  where
  open NS.+-*-Solver
  A = suc a′
  P = A N.* (c N.* c)
  Q = A N.* (A N.* b)
  hx : c N.* (A N.* (c N.+ c)) ≡ P N.+ P
  hx = solve 2 (λ a x → x :* (a :* (x :+ x)) := a :* (x :* x) :+ a :* (x :* x)) refl A c
  hy : b N.* (A N.* A) ≡ Q
  hy = solve 2 (λ a y → y :* (a :* a) := a :* (a :* y)) refl A b
  step : P N.+ P N.≤ P N.+ Q
  step = subst₂ N._≤_ hx (cong (P N.+_) hy) (h c A)

-- Propagation (S13): a release front turning a ⊗ c into b ⊗ c′ with no external work or information advances
-- admissibly exactly when the trigger cost c′ − c is met by the released exergy a − b.
propagation-iff : ∀ a b c c′ →
  (∃[ h ] (work {tensor a c} {tensor b c′} h ≡ 0 × info h ≡ 0)) ⇔ (free c′ N.+ free b N.≤ free a N.+ free c)
propagation-iff a b c c′ = mk⇔ (λ x → to (Equivalence.to iff x)) (λ le → Equivalence.from iff (from le))
  where
  open NS.+-*-Solver
  iff = admissible-iff (tensor a c) (tensor b c′) 0 0
  e₁ : free a N.+ free c N.+ 0 N.+ 0 ≡ free a N.+ free c
  e₁ = solve 2 (λ x y → x :+ y :+ con 0 :+ con 0 := x :+ y) refl (free a) (free c)
  e₂ : free b N.+ free c′ ≡ free c′ N.+ free b
  e₂ = NP.+-comm (free b) (free c′)
  to : free b N.+ free c′ N.≤ free a N.+ free c N.+ 0 N.+ 0 → free c′ N.+ free b N.≤ free a N.+ free c
  to = subst₂ N._≤_ e₂ e₁
  from : free c′ N.+ free b N.≤ free a N.+ free c → free b N.+ free c′ N.≤ free a N.+ free c N.+ 0 N.+ 0
  from = subst₂ N._≤_ (sym e₂) (sym e₁)
