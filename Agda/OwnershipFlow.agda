-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- UMST-Formal: OwnershipFlow.agda
--
-- Twin of Lean/OwnershipFlow.lean and Coq/OwnershipFlow.v: the ownership order of design instances (bg below one
-- atom fg c per owner, conflict on top), its join laws, monotonicity of a dependency closure (Star of the standard
-- library), the assignment record update, and noninterference of a first-order labelled calculus (base values,
-- pairs, projections, a zero test and a strict let; no lambda abstraction) after Abadi, Banerjee, Heintze and
-- Riecke, A core calculus of dependency, POPL 1999; the labelled lambda calculus with a strict let (Lambda), the
-- factorisation x = x′(p), zero information of a Background output and its SecondLaw consequence (ConditionalInformation
-- and Process by key), the least labelling of a dependency relation (Inference) and the lattice of grades over
-- EvidenceFormMeet (EvidenceProduct). No postulate.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module OwnershipFlow where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_)
import Data.Nat as Nat
open import Data.List using (List; []; _∷_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
open import Function using (_$_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
import Data.Nat.Properties as ℕP
open import Data.Rational using (ℚ; 0ℚ) renaming (_≤_ to _≤ℚ_; _+_ to _+ℚ_; _*_ to _*ℚ_; -_ to -ℚ_)
import Data.Rational.Properties as ℚP
open import ConditionalInformation using (mi; cmi; readout-conditional-zero; measurementEnergy; zero-info-zero-energy)
open import Process using (FeedbackProcess; SecondLaw; measureFeedback; feedback)
open import EvidenceFormMeet using (EvidenceForm; rank; meet; derived; bounded; measured; cited; policy; definition; absent)

data Own (C : Set) : Set where
  bg       : Own C
  fg       : C → Own C
  conflict : Own C

module Lattice {C : Set} (_≟_ : DecidableEquality C) where

  fgJoin : C → C → Own C
  fgJoin c d with c ≟ d
  ... | yes _ = fg c
  ... | no  _ = conflict

  infixl 6 _⊔_
  _⊔_ : Own C → Own C → Own C
  bg       ⊔ b        = b
  fg c     ⊔ bg       = fg c
  fg c     ⊔ fg d     = fgJoin c d
  fg _     ⊔ conflict = conflict
  conflict ⊔ _        = conflict

  -- The semilattice order: a ≤ b when a ⊔ b ≡ b (a record, so that its indices are inferred).
  record _≤_ (a b : Own C) : Set where
    constructor le
    field eq : a ⊔ b ≡ b
  open _≤_ public

  fgJoin-refl : ∀ c → fgJoin c c ≡ fg c
  fgJoin-refl c with c ≟ c
  ... | yes _ = refl
  ... | no ¬p = ⊥-elim (¬p refl)

  fgJoin-diff : ∀ {c d} → c ≢ d → fgJoin c d ≡ conflict
  fgJoin-diff {c} {d} c≢d with c ≟ d
  ... | yes p = ⊥-elim (c≢d p)
  ... | no  _ = refl

  -- own.join_idempotent
  join-idempotent : ∀ a → a ⊔ a ≡ a
  join-idempotent bg       = refl
  join-idempotent (fg c)   = fgJoin-refl c
  join-idempotent conflict = refl

  fgJoin-comm′ : ∀ c d → Dec (c ≡ d) → fgJoin c d ≡ fgJoin d c
  fgJoin-comm′ c .c (yes refl) = refl
  fgJoin-comm′ c d  (no c≢d)   = trans (fgJoin-diff c≢d) (sym (fgJoin-diff (λ e → c≢d (sym e))))

  fgJoin-comm : ∀ c d → fgJoin c d ≡ fgJoin d c
  fgJoin-comm c d = fgJoin-comm′ c d (c ≟ d)

  -- own.join_commutative
  join-commutative : ∀ a b → a ⊔ b ≡ b ⊔ a
  join-commutative bg       bg       = refl
  join-commutative bg       (fg _)   = refl
  join-commutative bg       conflict = refl
  join-commutative (fg _)   bg       = refl
  join-commutative (fg c)   (fg d)   = fgJoin-comm c d
  join-commutative (fg _)   conflict = refl
  join-commutative conflict bg       = refl
  join-commutative conflict (fg _)   = refl
  join-commutative conflict conflict = refl

  join-bg-right : ∀ a → a ⊔ bg ≡ a
  join-bg-right bg       = refl
  join-bg-right (fg _)   = refl
  join-bg-right conflict = refl

  fgJoin-conflict : ∀ x y → fgJoin x y ⊔ conflict ≡ conflict
  fgJoin-conflict x y with x ≟ y
  ... | yes _ = refl
  ... | no  _ = refl

  assoc-fff′ : ∀ x y z → Dec (x ≡ y) → Dec (y ≡ z) → fgJoin x y ⊔ fg z ≡ fg x ⊔ fgJoin y z
  assoc-fff′ x .x .x (yes refl) (yes refl) =
    trans (cong (_⊔ fg x) (fgJoin-refl x)) (cong (fg x ⊔_) (sym (fgJoin-refl x)))
  assoc-fff′ x .x z  (yes refl) (no x≢z)   =
    trans (cong (_⊔ fg z) (fgJoin-refl x)) (trans (fgJoin-diff x≢z) (sym (cong (fg x ⊔_) (fgJoin-diff x≢z))))
  assoc-fff′ x y .y  (no x≢y)   (yes refl) =
    trans (cong (_⊔ fg y) (fgJoin-diff x≢y)) (trans (sym (fgJoin-diff x≢y)) (cong (fg x ⊔_) (sym (fgJoin-refl y))))
  assoc-fff′ x y z   (no x≢y)   (no y≢z)   =
    trans (cong (_⊔ fg z) (fgJoin-diff x≢y)) (sym (cong (fg x ⊔_) (fgJoin-diff y≢z)))

  assoc-fff : ∀ x y z → fgJoin x y ⊔ fg z ≡ fg x ⊔ fgJoin y z
  assoc-fff x y z = assoc-fff′ x y z (x ≟ y) (y ≟ z)

  -- own.join_associative
  join-associative : ∀ a b c → (a ⊔ b) ⊔ c ≡ a ⊔ (b ⊔ c)
  join-associative bg       _        _        = refl
  join-associative (fg _)   bg       _        = refl
  join-associative (fg x)   (fg y)   bg       = join-bg-right (fgJoin x y)
  join-associative (fg x)   (fg y)   (fg z)   = assoc-fff x y z
  join-associative (fg x)   (fg y)   conflict = fgJoin-conflict x y
  join-associative (fg _)   conflict _        = refl
  join-associative conflict _        _        = refl

  -- own.bg_unit
  bg-unit : ∀ a → (bg ⊔ a ≡ a) × (a ⊔ bg ≡ a)
  bg-unit a = refl , join-bg-right a

  -- own.cross_owner_join_top
  cross-owner-join-top : ∀ {c d} → c ≢ d → fg c ⊔ fg d ≡ conflict
  cross-owner-join-top = fgJoin-diff

  ≤-refl : ∀ a → a ≤ a
  ≤-refl a = le (join-idempotent a)

  ≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
  ≤-trans {a} {b} {c} (le ab) (le bc) = le $
    trans (cong (a ⊔_) (sym bc)) (trans (sym (join-associative a b c)) (trans (cong (_⊔ c) ab) bc))

  ≤-antisym : ∀ {a b} → a ≤ b → b ≤ a → a ≡ b
  ≤-antisym {a} {b} (le ab) (le ba) = trans (sym ba) (trans (join-commutative b a) ab)

  ≤-join-left : ∀ a b → a ≤ (a ⊔ b)
  ≤-join-left a b = le $ trans (sym (join-associative a a b)) (cong (_⊔ b) (join-idempotent a))

  ≤-join-right : ∀ a b → b ≤ (a ⊔ b)
  ≤-join-right a b = le $ trans (cong (b ⊔_) (join-commutative a b))
                       (trans (eq (≤-join-left b a)) (join-commutative b a))

  join-least : ∀ {a b c} → a ≤ c → b ≤ c → (a ⊔ b) ≤ c
  join-least {a} {b} {c} (le ac) (le bc) = le $ trans (join-associative a b c) (trans (cong (a ⊔_) bc) ac)

  -- own.join_monotone
  join-monotone : ∀ {a a′ b b′} → a ≤ a′ → b ≤ b′ → (a ⊔ b) ≤ (a′ ⊔ b′)
  join-monotone {a} {a′} {b} {b′} aa bb =
    join-least (≤-trans aa (≤-join-left a′ b′)) (≤-trans bb (≤-join-right a′ b′))

  bg-≤ : ∀ a → bg ≤ a
  bg-≤ _ = le refl

  fg-≤-conflict : ∀ c → fg c ≤ conflict
  fg-≤-conflict _ = le refl

  conflict-≰-fg : ∀ c → ¬ (conflict ≤ fg c)
  conflict-≰-fg _ (le ())

  conflict≢fg : ∀ {e : C} → conflict ≢ fg e
  conflict≢fg ()

  fg-≤-fg′ : ∀ c d → Dec (c ≡ d) → fg c ≤ fg d → c ≡ d
  fg-≤-fg′ c d (yes p)   _ = p
  fg-≤-fg′ c d (no c≢d) (le h) = ⊥-elim (conflict≢fg (trans (sym (fgJoin-diff c≢d)) h))

  fg-≤-fg : ∀ {c d} → fg c ≤ fg d → c ≡ d
  fg-≤-fg {c} {d} = fg-≤-fg′ c d (c ≟ d)

  ≤-bg : ∀ {a} → a ≤ bg → a ≡ bg
  ≤-bg {bg} _ = refl
  ≤-bg {fg _} (le ())
  ≤-bg {conflict} (le ())

  -- own.order_chain: bg ≤ fg c ≤ conflict, and conflict lies below no atom.
  order-chain : ∀ c → (bg ≤ fg c) × (fg c ≤ conflict) × ¬ (conflict ≤ fg c)
  order-chain c = le refl , le refl , conflict-≰-fg c

  join-conflict-right : ∀ t → t ⊔ conflict ≡ conflict
  join-conflict-right bg       = refl
  join-conflict-right (fg _)   = refl
  join-conflict-right conflict = refl

  -- own.trust_algebra: the join is associative and conflict absorbs it.
  own-trust-algebra : ∀ a b c → ((a ⊔ b) ⊔ c ≡ a ⊔ (b ⊔ c)) × (∀ t → t ⊔ conflict ≡ conflict)
  own-trust-algebra a b c = join-associative a b c , join-conflict-right

  ----------------------------------------------------------------------
  -- Dependency closure
  ----------------------------------------------------------------------

  -- own.dep_monotone
  dep-monotone : ∀ {N : Set} (E : N → N → Set) (own : N → Own C) →
    (∀ {a b} → E a b → own b ≤ own a) → ∀ {a b} → Star E a b → own b ≤ own a
  dep-monotone E own hE ε        = ≤-refl _
  dep-monotone E own hE (e ◅ es) = ≤-trans (dep-monotone E own hE es) (hE e)

  dep-no-cross-owner : ∀ {N : Set} (E : N → N → Set) (own : N → Own C) →
    (∀ {a b} → E a b → own b ≤ own a) →
    ∀ {a b c d} → own a ≡ fg c → own b ≡ fg d → d ≢ c → Star E a b → ⊥
  dep-no-cross-owner E own hE {a} {b} {c} {d} ha hb d≢c path = d≢c (fg-≤-fg le′)
    where
      le′ : fg d ≤ fg c
      le′ = le (trans (cong₂ _⊔_ (sym hb) (sym ha)) (trans (eq (dep-monotone E own hE path)) ha))

  dep-bg-closure : ∀ {N : Set} (E : N → N → Set) (own : N → Own C) →
    (∀ {a b} → E a b → own b ≤ own a) →
    ∀ {a b} → own a ≡ bg → Star E a b → own b ≡ bg
  dep-bg-closure E own hE {a} {b} ha path =
    ≤-bg (le (trans (cong (own b ⊔_) (sym ha)) (trans (eq (dep-monotone E own hE path)) ha)))

------------------------------------------------------------------------
-- A witness graph: Background solver 0 and kernel 2, client instance 1 of owner 7.
------------------------------------------------------------------------

open Lattice Nat._≟_ using (le) renaming (_≤_ to _≤ℕ_; dep-bg-closure to dep-bg-closureℕ)

data WitnessEdge : ℕ → ℕ → Set where
  client-on-solver : WitnessEdge 1 0
  client-on-kernel : WitnessEdge 1 2
  solver-on-kernel : WitnessEdge 0 2

witnessOwn : ℕ → Own ℕ
witnessOwn zero          = bg
witnessOwn (suc zero)    = fg 7
witnessOwn (suc (suc _)) = bg

witness-edges-monotone : ∀ {a b} → WitnessEdge a b → witnessOwn b ≤ℕ witnessOwn a
witness-edges-monotone client-on-solver = le refl
witness-edges-monotone client-on-kernel = le refl
witness-edges-monotone solver-on-kernel = le refl

witness-solver-closure-bg : ∀ {b} → Star WitnessEdge 0 b → witnessOwn b ≡ bg
witness-solver-closure-bg = dep-bg-closureℕ WitnessEdge witnessOwn witness-edges-monotone refl

------------------------------------------------------------------------
-- Assignment record
------------------------------------------------------------------------

record Assignment (D H C : Set) : Set where
  constructor mkAssignment
  field
    content : D
    cls     : Own C
    holder  : H
open Assignment

assign : ∀ {D H C} → Assignment D H C → H → Assignment D H C
assign r h = record r { holder = h }

-- own.assign_preserves_content_and_class
assign-preserves-content-and-class : ∀ {D H C} (r : Assignment D H C) (h : H) →
  (content (assign r h) ≡ content r) × (cls (assign r h) ≡ cls r) × (holder (assign r h) ≡ h)
assign-preserves-content-and-class r h = refl , refl , refl

------------------------------------------------------------------------
-- Labelled calculus
------------------------------------------------------------------------

data Val : Set where
  vnat  : ℕ → Val
  vpair : Val → Val → Val

data Term : Set where
  tvar  : ℕ → Term
  tlit  : ℕ → Term
  tadd  : Term → Term → Term
  tpair : Term → Term → Term
  tfst  : Term → Term
  tsnd  : Term → Term
  tifz  : Term → Term → Term → Term
  tlet  : Term → Term → Term

extend : ∀ {A : Set} → A → (ℕ → A) → ℕ → A
extend x f zero    = x
extend x f (suc n) = f n

addV : Maybe Val → Maybe Val → Maybe Val
addV (just (vnat m)) (just (vnat n)) = just (vnat (m + n))
addV _ _ = nothing

pairV : Maybe Val → Maybe Val → Maybe Val
pairV (just u) (just v) = just (vpair u v)
pairV _ _ = nothing

fstV : Maybe Val → Maybe Val
fstV (just (vpair u _)) = just u
fstV _ = nothing

sndV : Maybe Val → Maybe Val
sndV (just (vpair _ v)) = just v
sndV _ = nothing

ifzV : Maybe Val → Maybe Val → Maybe Val → Maybe Val
ifzV (just (vnat zero))    a _ = a
ifzV (just (vnat (suc _))) _ b = b
ifzV _ _ _ = nothing

letV : Maybe Val → (Val → Maybe Val) → Maybe Val
letV (just v) k = k v
letV nothing  _ = nothing

-- Environment-based evaluation; nothing is the typed refusal of a stuck term.
eval : (ℕ → Val) → Term → Maybe Val
eval ρ (tvar i)     = just (ρ i)
eval ρ (tlit n)     = just (vnat n)
eval ρ (tadd a b)   = addV (eval ρ a) (eval ρ b)
eval ρ (tpair a b)  = pairV (eval ρ a) (eval ρ b)
eval ρ (tfst a)     = fstV (eval ρ a)
eval ρ (tsnd a)     = sndV (eval ρ a)
eval ρ (tifz c a b) = ifzV (eval ρ c) (eval ρ a) (eval ρ b)
eval ρ (tlet a b)   = letV (eval ρ a) (λ v → eval (extend v ρ) b)

letV-cong : ∀ {m₁ m₂ : Maybe Val} {f g : Val → Maybe Val} → m₁ ≡ m₂ → (∀ v → f v ≡ g v) → letV m₁ f ≡ letV m₂ g
letV-cong {just v}  refl h = h v
letV-cong {nothing} refl h = refl

cong₃ : ∀ {A B D E : Set} (f : A → B → D → E) {x x′ y y′ z z′} → x ≡ x′ → y ≡ y′ → z ≡ z′ → f x y z ≡ f x′ y′ z′
cong₃ f refl refl refl = refl

module Calculus {C : Set} (_≟_ : DecidableEquality C) where
  open Lattice _≟_

  data HasLabel : (ℕ → Own C) → Term → Own C → Set where
    var  : ∀ {Γ i} → HasLabel Γ (tvar i) (Γ i)
    lit  : ∀ {Γ n} → HasLabel Γ (tlit n) bg
    add  : ∀ {Γ a b l₁ l₂} → HasLabel Γ a l₁ → HasLabel Γ b l₂ → HasLabel Γ (tadd a b) (l₁ ⊔ l₂)
    pair : ∀ {Γ a b l₁ l₂} → HasLabel Γ a l₁ → HasLabel Γ b l₂ → HasLabel Γ (tpair a b) (l₁ ⊔ l₂)
    fst  : ∀ {Γ a l} → HasLabel Γ a l → HasLabel Γ (tfst a) l
    snd  : ∀ {Γ a l} → HasLabel Γ a l → HasLabel Γ (tsnd a) l
    ifz  : ∀ {Γ c a b l₀ l₁ l₂} → HasLabel Γ c l₀ → HasLabel Γ a l₁ → HasLabel Γ b l₂ →
           HasLabel Γ (tifz c a b) (l₀ ⊔ (l₁ ⊔ l₂))
    lett : ∀ {Γ a b l₁ l₂} → HasLabel Γ a l₁ → HasLabel (extend l₁ Γ) b l₂ → HasLabel Γ (tlet a b) (l₁ ⊔ l₂)
    sub  : ∀ {Γ t l l′} → HasLabel Γ t l → l ≤ l′ → HasLabel Γ t l′

  Agree : (ℕ → Own C) → Own C → (ℕ → Val) → (ℕ → Val) → Set
  Agree Γ l ρ₁ ρ₂ = ∀ x → Γ x ≤ l → ρ₁ x ≡ ρ₂ x

  agree-mono : ∀ {Γ l l′ ρ₁ ρ₂} → Agree Γ l′ ρ₁ ρ₂ → l ≤ l′ → Agree Γ l ρ₁ ρ₂
  agree-mono h hl x hx = h x (≤-trans hx hl)

  -- own.noninterference: induction on the typing derivation.
  noninterference : ∀ {Γ t l} → HasLabel Γ t l → ∀ ρ₁ ρ₂ → Agree Γ l ρ₁ ρ₂ → eval ρ₁ t ≡ eval ρ₂ t
  noninterference {Γ} (var {i = i}) ρ₁ ρ₂ hag = cong just (hag i (≤-refl (Γ i)))
  noninterference lit ρ₁ ρ₂ hag = refl
  noninterference (add {l₁ = l₁} {l₂ = l₂} ha hb) ρ₁ ρ₂ hag =
    cong₂ addV (noninterference ha ρ₁ ρ₂ (agree-mono hag (≤-join-left l₁ l₂)))
               (noninterference hb ρ₁ ρ₂ (agree-mono hag (≤-join-right l₁ l₂)))
  noninterference (pair {l₁ = l₁} {l₂ = l₂} ha hb) ρ₁ ρ₂ hag =
    cong₂ pairV (noninterference ha ρ₁ ρ₂ (agree-mono hag (≤-join-left l₁ l₂)))
                (noninterference hb ρ₁ ρ₂ (agree-mono hag (≤-join-right l₁ l₂)))
  noninterference (fst ha) ρ₁ ρ₂ hag = cong fstV (noninterference ha ρ₁ ρ₂ hag)
  noninterference (snd ha) ρ₁ ρ₂ hag = cong sndV (noninterference ha ρ₁ ρ₂ hag)
  noninterference (ifz {l₀ = l₀} {l₁ = l₁} {l₂ = l₂} hc ha hb) ρ₁ ρ₂ hag =
    cong₃ ifzV (noninterference hc ρ₁ ρ₂ (agree-mono hag (≤-join-left l₀ (l₁ ⊔ l₂))))
               (noninterference ha ρ₁ ρ₂ (agree-mono hag (≤-trans (≤-join-left l₁ l₂) (≤-join-right l₀ (l₁ ⊔ l₂)))))
               (noninterference hb ρ₁ ρ₂ (agree-mono hag (≤-trans (≤-join-right l₁ l₂) (≤-join-right l₀ (l₁ ⊔ l₂)))))
  noninterference {Γ} (lett {l₁ = l₁} {l₂ = l₂} ha hb) ρ₁ ρ₂ hag =
    letV-cong (noninterference ha ρ₁ ρ₂ (agree-mono hag (≤-join-left l₁ l₂)))
              (λ v → noninterference hb (extend v ρ₁) (extend v ρ₂) (ext v))
    where
      ext : ∀ v → Agree (extend l₁ Γ) l₂ (extend v ρ₁) (extend v ρ₂)
      ext v zero    _  = refl
      ext v (suc n) hx = hag n (≤-trans hx (≤-join-right l₁ l₂))
  noninterference (sub h hl) ρ₁ ρ₂ hag = noninterference h ρ₁ ρ₂ (agree-mono hag hl)

  -- The headline case l = bg.
  noninterference-bg : ∀ {Γ t} → HasLabel Γ t bg → ∀ ρ₁ ρ₂ → (∀ x → Γ x ≡ bg → ρ₁ x ≡ ρ₂ x) →
    eval ρ₁ t ≡ eval ρ₂ t
  noninterference-bg h ρ₁ ρ₂ hag = noninterference h ρ₁ ρ₂ (λ x hx → hag x (≤-bg hx))

------------------------------------------------------------------------
-- Labelled lambda calculus: shapes carry labels (arr s₁ ℓa s₂ ℓr names the argument label ℓa and the latent result
-- label ℓr); terms are intrinsically shaped over a context of labelled entries; evaluation is a total denotational
-- semantics; noninterference is the fundamental lemma of a logical relation, by induction on the labelling.
------------------------------------------------------------------------

module Lambda {C : Set} (_≟_ : DecidableEquality C) where
  open Lattice _≟_

  data Ty : Set where
    nat  : Ty
    prod : Ty → Ty → Ty
    arr  : Ty → Own C → Ty → Own C → Ty

  ⟦_⟧ : Ty → Set
  ⟦ nat ⟧          = ℕ
  ⟦ prod a b ⟧     = ⟦ a ⟧ × ⟦ b ⟧
  ⟦ arr a _ b _ ⟧  = ⟦ a ⟧ → ⟦ b ⟧

  Entry : Set
  Entry = Ty × Own C

  data Var : List Entry → Entry → Set where
    here  : ∀ {Γ e} → Var (e ∷ Γ) e
    there : ∀ {Γ e e′} → Var Γ e → Var (e′ ∷ Γ) e

  data Tm (Γ : List Entry) : Ty → Set where
    var  : ∀ {s ℓ} → Var Γ (s , ℓ) → Tm Γ s
    lit  : ℕ → Tm Γ nat
    add  : Tm Γ nat → Tm Γ nat → Tm Γ nat
    pair : ∀ {s₁ s₂} → Tm Γ s₁ → Tm Γ s₂ → Tm Γ (prod s₁ s₂)
    fst  : ∀ {s₁ s₂} → Tm Γ (prod s₁ s₂) → Tm Γ s₁
    snd  : ∀ {s₁ s₂} → Tm Γ (prod s₁ s₂) → Tm Γ s₂
    ifz  : ∀ {s} → Tm Γ nat → Tm Γ s → Tm Γ s → Tm Γ s
    lam  : ∀ {s₁ ℓa s₂ ℓr} → Tm ((s₁ , ℓa) ∷ Γ) s₂ → Tm Γ (arr s₁ ℓa s₂ ℓr)
    app  : ∀ {s₁ ℓa s₂ ℓr} → Tm Γ (arr s₁ ℓa s₂ ℓr) → Tm Γ s₁ → Tm Γ s₂
    letE : ∀ {s₁ ℓ s₂} → Tm Γ s₁ → Tm ((s₁ , ℓ) ∷ Γ) s₂ → Tm Γ s₂

  Env : List Entry → Set
  Env []      = ⊤
  Env (e ∷ Γ) = ⟦ proj₁ e ⟧ × Env Γ

  lookup : ∀ {Γ e} → Var Γ e → Env Γ → ⟦ proj₁ e ⟧
  lookup here      ρ = proj₁ ρ
  lookup (there x) ρ = lookup x (proj₂ ρ)

  ifzN : ∀ {A : Set} → ℕ → A → A → A
  ifzN zero    a _ = a
  ifzN (suc _) _ b = b

  leval : ∀ {Γ s} → Tm Γ s → Env Γ → ⟦ s ⟧
  leval (var x)     ρ = lookup x ρ
  leval (lit n)     ρ = n
  leval (add a b)   ρ = leval a ρ + leval b ρ
  leval (pair a b)  ρ = leval a ρ , leval b ρ
  leval (fst a)     ρ = proj₁ (leval a ρ)
  leval (snd a)     ρ = proj₂ (leval a ρ)
  leval (ifz c a b) ρ = ifzN (leval c ρ) (leval a ρ) (leval b ρ)
  leval (lam b)     ρ = λ v → leval b (v , ρ)
  leval (app f x)   ρ = leval f ρ (leval x ρ)
  leval (letE a b)  ρ = leval b (leval a ρ , ρ)

  data Lab : ∀ {Γ s} → Tm Γ s → Own C → Set where
    lvar  : ∀ {Γ s ℓ} (x : Var Γ (s , ℓ)) → Lab (var x) ℓ
    llit  : ∀ {Γ n} → Lab {Γ} (lit n) bg
    ladd  : ∀ {Γ} {a b : Tm Γ nat} {l₁ l₂} → Lab a l₁ → Lab b l₂ → Lab (add a b) (l₁ ⊔ l₂)
    lpair : ∀ {Γ s₁ s₂} {a : Tm Γ s₁} {b : Tm Γ s₂} {l₁ l₂} → Lab a l₁ → Lab b l₂ → Lab (pair a b) (l₁ ⊔ l₂)
    lfst  : ∀ {Γ s₁ s₂} {a : Tm Γ (prod s₁ s₂)} {l} → Lab a l → Lab (fst a) l
    lsnd  : ∀ {Γ s₁ s₂} {a : Tm Γ (prod s₁ s₂)} {l} → Lab a l → Lab (snd a) l
    lifz  : ∀ {Γ s} {c : Tm Γ nat} {a b : Tm Γ s} {l₀ l₁ l₂} → Lab c l₀ → Lab a l₁ → Lab b l₂ →
            Lab (ifz c a b) (l₀ ⊔ (l₁ ⊔ l₂))
    llam  : ∀ {Γ s₁ ℓa s₂ ℓr} {b : Tm ((s₁ , ℓa) ∷ Γ) s₂} → Lab b ℓr → Lab (lam {ℓr = ℓr} b) bg
    lapp  : ∀ {Γ s₁ ℓa s₂ ℓr} {f : Tm Γ (arr s₁ ℓa s₂ ℓr)} {x : Tm Γ s₁} {lf lx} →
            Lab f lf → Lab x lx → lx ≤ ℓa → Lab (app f x) (ℓr ⊔ lf)
    llet  : ∀ {Γ s₁ ℓ s₂} {a : Tm Γ s₁} {b : Tm ((s₁ , ℓ) ∷ Γ) s₂} {l₂} → Lab a ℓ → Lab b l₂ →
            Lab (letE a b) (ℓ ⊔ l₂)
    lsub  : ∀ {Γ s} {t : Tm Γ s} {l l′} → Lab t l → l ≤ l′ → Lab t l′

  VRel : Own C → (s : Ty) → ⟦ s ⟧ → ⟦ s ⟧ → Set
  VRel o nat               a b = a ≡ b
  VRel o (prod s₁ s₂)      a b = VRel o s₁ (proj₁ a) (proj₁ b) × VRel o s₂ (proj₂ a) (proj₂ b)
  VRel o (arr s₁ ℓa s₂ ℓr) f g = ∀ v w → (ℓa ≤ o → VRel o s₁ v w) → ℓr ≤ o → VRel o s₂ (f v) (g w)

  LRel : Own C → (s : Ty) → Own C → ⟦ s ⟧ → ⟦ s ⟧ → Set
  LRel o s ℓ v w = ℓ ≤ o → VRel o s v w

  EnvRel : Own C → (Γ : List Entry) → Env Γ → Env Γ → Set
  EnvRel o []      _ _  = ⊤
  EnvRel o (e ∷ Γ) ρ ρ′ = LRel o (proj₁ e) (proj₂ e) (proj₁ ρ) (proj₁ ρ′) × EnvRel o Γ (proj₂ ρ) (proj₂ ρ′)

  lookup-rel : ∀ {o Γ e} (x : Var Γ e) {ρ₁ ρ₂} → EnvRel o Γ ρ₁ ρ₂ →
    LRel o (proj₁ e) (proj₂ e) (lookup x ρ₁) (lookup x ρ₂)
  lookup-rel here      (h , _) = h
  lookup-rel (there x) (_ , h) = lookup-rel x h

  ifzN-rel : ∀ {o s m n} {a₁ a₂ b₁ b₂ : ⟦ s ⟧} → m ≡ n → VRel o s a₁ a₂ → VRel o s b₁ b₂ →
    VRel o s (ifzN m a₁ b₁) (ifzN n a₂ b₂)
  ifzN-rel {m = zero}  refl ra _  = ra
  ifzN-rel {m = suc _} refl _  rb = rb

  -- The fundamental lemma of the logical relation.
  fundamental : ∀ o {Γ s} {t : Tm Γ s} {l} → Lab t l → ∀ ρ₁ ρ₂ → EnvRel o Γ ρ₁ ρ₂ →
    LRel o s l (leval t ρ₁) (leval t ρ₂)
  fundamental o (lvar x) ρ₁ ρ₂ hρ = lookup-rel x hρ
  fundamental o llit ρ₁ ρ₂ hρ _ = refl
  fundamental o (ladd {l₁ = l₁} {l₂ = l₂} ha hb) ρ₁ ρ₂ hρ hl =
    cong₂ _+_ (fundamental o ha ρ₁ ρ₂ hρ (≤-trans (≤-join-left l₁ l₂) hl))
              (fundamental o hb ρ₁ ρ₂ hρ (≤-trans (≤-join-right l₁ l₂) hl))
  fundamental o (lpair {l₁ = l₁} {l₂ = l₂} ha hb) ρ₁ ρ₂ hρ hl =
    fundamental o ha ρ₁ ρ₂ hρ (≤-trans (≤-join-left l₁ l₂) hl) ,
    fundamental o hb ρ₁ ρ₂ hρ (≤-trans (≤-join-right l₁ l₂) hl)
  fundamental o (lfst ha) ρ₁ ρ₂ hρ hl = proj₁ (fundamental o ha ρ₁ ρ₂ hρ hl)
  fundamental o (lsnd ha) ρ₁ ρ₂ hρ hl = proj₂ (fundamental o ha ρ₁ ρ₂ hρ hl)
  fundamental o (lifz {l₀ = l₀} {l₁ = l₁} {l₂ = l₂} hc ha hb) ρ₁ ρ₂ hρ hl =
    ifzN-rel (fundamental o hc ρ₁ ρ₂ hρ (≤-trans (≤-join-left l₀ (l₁ ⊔ l₂)) hl))
             (fundamental o ha ρ₁ ρ₂ hρ (≤-trans (≤-trans (≤-join-left l₁ l₂) (≤-join-right l₀ (l₁ ⊔ l₂))) hl))
             (fundamental o hb ρ₁ ρ₂ hρ (≤-trans (≤-trans (≤-join-right l₁ l₂) (≤-join-right l₀ (l₁ ⊔ l₂))) hl))
  fundamental o (llam hb) ρ₁ ρ₂ hρ _ v w hvw hr = fundamental o hb (v , ρ₁) (w , ρ₂) (hvw , hρ) hr
  fundamental o (lapp {ℓr = ℓr} {lf = lf} hf hx hlx) ρ₁ ρ₂ hρ hl =
    fundamental o hf ρ₁ ρ₂ hρ (≤-trans (≤-join-right ℓr lf) hl) _ _
      (λ ha → fundamental o hx ρ₁ ρ₂ hρ (≤-trans hlx ha)) (≤-trans (≤-join-left ℓr lf) hl)
  fundamental o (llet {ℓ = ℓ} {a = a} {l₂ = l₂} ha hb) ρ₁ ρ₂ hρ hl =
    fundamental o hb (leval a ρ₁ , ρ₁) (leval a ρ₂ , ρ₂) ((λ h → fundamental o ha ρ₁ ρ₂ hρ h) , hρ)
      (≤-trans (≤-join-right ℓ l₂) hl)
  fundamental o (lsub h hll) ρ₁ ρ₂ hρ hl = fundamental o h ρ₁ ρ₂ hρ (≤-trans hll hl)

  data Ground : Ty → Set where
    gnat  : Ground nat
    gprod : ∀ {a b} → Ground a → Ground b → Ground (prod a b)

  ground-to-eq : ∀ {o s} → Ground s → ∀ {v w : ⟦ s ⟧} → VRel o s v w → v ≡ w
  ground-to-eq gnat          h         = h
  ground-to-eq (gprod ga gb) (h₁ , h₂) = cong₂ _,_ (ground-to-eq ga h₁) (ground-to-eq gb h₂)

  ground-of-eq : ∀ {o s} → Ground s → ∀ {v w : ⟦ s ⟧} → v ≡ w → VRel o s v w
  ground-of-eq gnat          refl = refl
  ground-of-eq (gprod ga gb) refl = ground-of-eq ga refl , ground-of-eq gb refl

  GroundCtx : List Entry → Set
  GroundCtx []      = ⊤
  GroundCtx (e ∷ Γ) = Ground (proj₁ e) × GroundCtx Γ

  -- Agreement on every variable whose label is at most l.
  LAgree : Own C → (Γ : List Entry) → Env Γ → Env Γ → Set
  LAgree l []      _ _  = ⊤
  LAgree l (e ∷ Γ) ρ ρ′ = (proj₂ e ≤ l → proj₁ ρ ≡ proj₁ ρ′) × LAgree l Γ (proj₂ ρ) (proj₂ ρ′)

  envRel-of-agree : ∀ l {Γ} → GroundCtx Γ → ∀ {ρ₁ ρ₂} → LAgree l Γ ρ₁ ρ₂ → EnvRel l Γ ρ₁ ρ₂
  envRel-of-agree l {[]}    _        _         = tt
  envRel-of-agree l {e ∷ Γ} (g , gs) (h , hs) =
    (λ hl → ground-of-eq g (h hl)) , envRel-of-agree l gs hs

  -- own.noninterference: a term of ground shape labelled l, over a context of ground entries, evaluates to equal
  -- results under two environments that agree on every variable whose label is at most l.
  noninterference-lambda : ∀ {Γ s} {t : Tm Γ s} {l} → Lab t l → Ground s → GroundCtx Γ →
    ∀ ρ₁ ρ₂ → LAgree l Γ ρ₁ ρ₂ → leval t ρ₁ ≡ leval t ρ₂
  noninterference-lambda {l = l} h hs hΓ ρ₁ ρ₂ hag =
    ground-to-eq hs (fundamental l h ρ₁ ρ₂ (envRel-of-agree l hΓ hag) (≤-refl l))

  noninterference-lambda-bg : ∀ {Γ s} {t : Tm Γ s} → Lab t bg → Ground s → GroundCtx Γ →
    ∀ ρ₁ ρ₂ → LAgree bg Γ ρ₁ ρ₂ → leval t ρ₁ ≡ leval t ρ₂
  noninterference-lambda-bg = noninterference-lambda

  -- fst (3, λy. h) reads the Foreground variable h inside an unapplied closure and is labelled Background.
  witness-unapplied-closure-bg : ∀ c →
    Lab {(nat , fg c) ∷ []} (fst (pair (lit 3) (lam {s₁ = nat} {ℓa = bg} {ℓr = fg c} (var (there here))))) bg
  witness-unapplied-closure-bg c = lsub (lfst (lpair llit (llam (lvar (there here))))) (≤-refl bg)

  -- own.curry_to_background: if the context extended by p at fg c labels t at l, the context labels λp. t at bg with
  -- argument label fg c and latent label l, and its application to a term p labelled at most fg c is labelled l and
  -- evaluates to t at the value of p: the curry isomorphism as the soundness of the factorisation x = x′(p). The
  -- llam rule asks nothing of Γ, so this holds for every context, in particular one whose every variable is bg.
  curry-to-background : ∀ {Γ s₁ c s₂ l} {t : Tm ((s₁ , fg c) ∷ Γ) s₂} → Lab t l →
    Lab (lam {ℓr = l} t) bg ×
    (∀ {p : Tm Γ s₁} {lp} → Lab p lp → lp ≤ fg c →
      Lab (app (lam {ℓr = l} t) p) l × (∀ ρ → leval (app (lam {ℓr = l} t) p) ρ ≡ leval t (leval p ρ , ρ)))
  curry-to-background {l = l} {t = t} h =
    llam h , λ {p} hp hlp → subst (Lab (app (lam {ℓr = l} t) p)) (join-bg-right l) (lapp (llam h) hp hlp) , λ ρ → refl

  -- own.noninterference_zero_information: for a bg-labelled term of ground shape over a ground context and
  -- environments built from Foreground inputs x and Background inputs y that agree on every bg variable whenever y
  -- agrees, the output is a readout of the Background inputs alone (own.noninterference); over the entropies of the
  -- history a readout carries I(X; Y₂ | Y₁) = 0 with a zero measurement-cost bound (readout-conditional-zero,
  -- zero-info-zero-energy), and with independent inputs the information of the output, between 0 and that of the
  -- product joint, is 0 with a zero bound.
  noninterference-zero-information : ∀ {Γ s} {t : Tm Γ s} → Lab t bg → Ground s → GroundCtx Γ →
    ∀ {X Y O : Set} (x₀ : X) (env : X → Y → Env Γ) (obs : ⟦ s ⟧ → O) →
    (∀ x x′ y → LAgree bg Γ (env x y) (env x′ y)) →
    (∀ x y → obs (leval t (env x y)) ≡ obs (leval t (env x₀ y))) ×
    (∀ hX hY₁ hXY₁ hY hXY kBT → mi hX hY₁ hXY₁ ≤ℚ mi hX hY hXY → mi hX hY hXY ≤ℚ mi hX hY₁ hXY₁ →
       (cmi hXY₁ hY hY₁ hXY ≡ 0ℚ) × (measurementEnergy kBT (cmi hXY₁ hY hY₁ hXY) ≡ 0ℚ)) ×
    (∀ iOut iProd kBT → iOut ≤ℚ iProd → iProd ≡ 0ℚ → 0ℚ ≤ℚ iOut →
       (iOut ≡ 0ℚ) × (measurementEnergy kBT iOut ≡ 0ℚ))
  noninterference-zero-information h hs hΓ x₀ env obs hag =
    (λ x y → cong obs (noninterference-lambda h hs hΓ (env x y) (env x₀ y) (hag x x₀ y))) ,
    (λ hX hY₁ hXY₁ hY hXY kBT h₁ h₂ →
       readout-conditional-zero hX hY₁ hXY₁ hY hXY h₁ h₂ ,
       trans (cong (measurementEnergy kBT) (readout-conditional-zero hX hY₁ hXY₁ hY hXY h₁ h₂))
             (zero-info-zero-energy kBT)) ,
    (λ iOut iProd kBT h₁ e h₃ →
       ℚP.≤-antisym (subst (iOut ≤ℚ_) e h₁) h₃ ,
       trans (cong (measurementEnergy kBT) (ℚP.≤-antisym (subst (iOut ≤ℚ_) e h₁) h₃)) (zero-info-zero-energy kBT))

  -- own.background_feedback_extracts_no_work: a feedback process whose information is that of the output of a
  -- bg-labelled term about independent Foreground inputs satisfies the one predicate SecondLaw (measureFeedback f)
  -- (feedback I) exactly when W_ext ≤ -ΔF: the two types are equal. Regime: finite distributions, independent
  -- inputs, the k_B T of f.
  background-feedback-extracts-no-work : ∀ {Γ s} {t : Tm Γ s} → Lab t bg → Ground s → GroundCtx Γ →
    ∀ {X Y O : Set} (x₀ : X) (env : X → Y → Env Γ) (obs : ⟦ s ⟧ → O) →
    (∀ x x′ y → LAgree bg Γ (env x y) (env x′ y)) →
    ∀ (f : FeedbackProcess) iOut iProd → iOut ≤ℚ iProd → iProd ≡ 0ℚ → 0ℚ ≤ℚ iOut →
    (∀ x y → obs (leval t (env x y)) ≡ obs (leval t (env x₀ y))) ×
    (SecondLaw (measureFeedback f) (feedback iOut) ≡
      (FeedbackProcess.extWork f ≤ℚ -ℚ FeedbackProcess.deltaFreeEnergy f))
  background-feedback-extracts-no-work h hs hΓ x₀ env obs hag f iOut iProd h₁ e h₃ =
    proj₁ (noninterference-zero-information h hs hΓ x₀ env obs hag) ,
    trans (cong (λ i → W ≤ℚ (-ℚ dF) +ℚ k *ℚ i) noInfo)
          (cong (W ≤ℚ_) (trans (cong ((-ℚ dF) +ℚ_) (ℚP.*-zeroʳ k)) (ℚP.+-identityʳ (-ℚ dF))))
    where
      W = FeedbackProcess.extWork f
      dF = FeedbackProcess.deltaFreeEnergy f
      k = FeedbackProcess.kBT f
      noInfo : iOut ≡ 0ℚ
      noInfo = proj₁ (proj₂ (proj₂ (noninterference-zero-information h hs hΓ x₀ env obs hag)) iOut iProd k h₁ e h₃)

------------------------------------------------------------------------
-- Least label inference over a dependency relation
------------------------------------------------------------------------

module Inference {C : Set} (_≟_ : DecidableEquality C) where
  open Lattice _≟_

  joinOver : ∀ {N : Set} → (N → Own C) → List N → Own C
  joinOver f []       = bg
  joinOver f (b ∷ bs) = f b ⊔ joinOver f bs

  joinOver-mem : ∀ {N : Set} (f : N → Own C) {xs b} → b ∈ xs → f b ≤ joinOver f xs
  joinOver-mem f {x ∷ xs} (here refl) = ≤-join-left (f x) (joinOver f xs)
  joinOver-mem f {x ∷ xs} (there m)   = ≤-trans (joinOver-mem f m) (≤-join-right (f x) (joinOver f xs))

  joinOver-least : ∀ {N : Set} (f : N → Own C) xs {u} → (∀ {b} → b ∈ xs → f b ≤ u) → joinOver f xs ≤ u
  joinOver-least f []       h = bg-≤ _
  joinOver-least f (x ∷ xs) h = join-least (h (here refl)) (joinOver-least f xs (λ m → h (there m)))

  -- own.label_inference_least: on a dependency relation E whose closure from each node is the finite list reach a and
  -- whose out-edges are the finite list succ a, with declared labels base, L a = the join of base over reach a
  -- satisfies base a ≤ L a and L b ≤ L a on every edge, lies below every labelling that does, and is the fixed point
  -- L a = base a ⊔ (the join of L over succ a): the least fixed point.
  label-inference-least : ∀ {N : Set} (E : N → N → Set) (base : N → Own C) (reach succ : N → List N) →
    (∀ {a b} → b ∈ reach a → Star E a b) → (∀ {a b} → Star E a b → b ∈ reach a) →
    (∀ {a b} → b ∈ succ a → E a b) → (∀ {a b} → E a b → b ∈ succ a) →
    (∀ a → base a ≤ joinOver base (reach a)) ×
    (∀ {a b} → E a b → joinOver base (reach b) ≤ joinOver base (reach a)) ×
    (∀ (L : N → Own C) → (∀ a → base a ≤ L a) → (∀ {a b} → E a b → L b ≤ L a) →
       ∀ a → joinOver base (reach a) ≤ L a) ×
    (∀ a → joinOver base (reach a) ≡ base a ⊔ joinOver (λ b → joinOver base (reach b)) (succ a))
  label-inference-least {N} E base reach succ rOut rIn sOut sIn = p₁ , p₂ , p₃ , p₄
    where
      p₁ : ∀ a → base a ≤ joinOver base (reach a)
      p₁ a = joinOver-mem base (rIn ε)
      p₂ : ∀ {a b} → E a b → joinOver base (reach b) ≤ joinOver base (reach a)
      p₂ {a} {b} e = joinOver-least base (reach b) (λ m → joinOver-mem base (rIn (e ◅ rOut m)))
      p₃ : ∀ (L : N → Own C) → (∀ a → base a ≤ L a) → (∀ {a b} → E a b → L b ≤ L a) →
           ∀ a → joinOver base (reach a) ≤ L a
      p₃ L hb hE a = joinOver-least base (reach a) (λ {x} m → ≤-trans (hb x) (dep-monotone E L hE (rOut m)))
      R : N → Own C
      R b = joinOver base (reach b)
      step : ∀ {a x} → Star E a x → base x ≤ (base a ⊔ joinOver R (succ a))
      step {a} ε = ≤-join-left (base a) (joinOver R (succ a))
      step {a} {x} (e ◅ path) =
        ≤-trans (joinOver-mem base (rIn path))
          (≤-trans (joinOver-mem R (sIn e)) (≤-join-right (base a) (joinOver R (succ a))))
      p₄ : ∀ a → joinOver base (reach a) ≡ base a ⊔ joinOver R (succ a)
      p₄ a = ≤-antisym (joinOver-least base (reach a) (λ m → step (rOut m)))
                       (join-least (p₁ a) (joinOver-least R (succ a) (λ m → p₂ (sOut m))))

------------------------------------------------------------------------
-- The product of the evidence meet order (EvidenceFormMeet, the evidence_form.* rows) and the dual ownership order
------------------------------------------------------------------------

module EvidenceProduct {C : Set} (_≟_ : DecidableEquality C) where
  open Lattice _≟_

  ejoin : EvidenceForm → EvidenceForm → EvidenceForm
  ejoin a b with rank a Nat.≤? rank b
  ... | yes _ = b
  ... | no  _ = a

  unrank : ℕ → EvidenceForm
  unrank 0 = absent
  unrank 1 = definition
  unrank 2 = policy
  unrank 3 = cited
  unrank 4 = measured
  unrank 5 = bounded
  unrank _ = derived

  unrank-rank : ∀ a → unrank (rank a) ≡ a
  unrank-rank derived    = refl
  unrank-rank bounded    = refl
  unrank-rank measured   = refl
  unrank-rank cited      = refl
  unrank-rank policy     = refl
  unrank-rank definition = refl
  unrank-rank absent     = refl

  rank-inj : ∀ {a b} → rank a ≡ rank b → a ≡ b
  rank-inj {a} {b} e = trans (sym (unrank-rank a)) (trans (cong unrank e) (unrank-rank b))

  meet-≤ : ∀ a b → meet a b ≡ a → rank a Nat.≤ rank b
  meet-≤ a b e with rank a Nat.≤? rank b
  ... | yes p = p
  ... | no  _ = subst (λ z → rank z Nat.≤ rank b) e ℕP.≤-refl

  ≤-meet : ∀ a b → rank a Nat.≤ rank b → meet a b ≡ a
  ≤-meet a b h with rank a Nat.≤? rank b
  ... | yes _ = refl
  ... | no ¬p = ⊥-elim (¬p h)

  rank-meet : ∀ a b → rank (meet a b) ≡ rank a Nat.⊓ rank b
  rank-meet a b with rank a Nat.≤? rank b
  ... | yes p = sym (ℕP.m≤n⇒m⊓n≡m p)
  ... | no ¬p = sym (ℕP.m≥n⇒m⊓n≡n (ℕP.≰⇒≥ ¬p))

  rank-ejoin : ∀ a b → rank (ejoin a b) ≡ rank a Nat.⊔ rank b
  rank-ejoin a b with rank a Nat.≤? rank b
  ... | yes p = sym (ℕP.m≤n⇒m⊔n≡n p)
  ... | no ¬p = sym (ℕP.m≥n⇒m⊔n≡m (ℕP.≰⇒≥ ¬p))

  fgMeet : C → C → Own C
  fgMeet c d with c ≟ d
  ... | yes _ = fg c
  ... | no  _ = bg

  ownMeet : Own C → Own C → Own C
  ownMeet conflict b        = b
  ownMeet (fg c)   conflict = fg c
  ownMeet (fg c)   (fg d)   = fgMeet c d
  ownMeet (fg _)   bg       = bg
  ownMeet bg       _        = bg

  fgMeet-refl : ∀ c → fgMeet c c ≡ fg c
  fgMeet-refl c with c ≟ c
  ... | yes _ = refl
  ... | no ¬p = ⊥-elim (¬p refl)

  fgMeet-left : ∀ c d → fgMeet c d ≤ fg c
  fgMeet-left c d with c ≟ d
  ... | yes _ = ≤-refl (fg c)
  ... | no  _ = bg-≤ (fg c)

  fgMeet-right : ∀ c d → fgMeet c d ≤ fg d
  fgMeet-right c d with c ≟ d
  ... | yes refl = ≤-refl (fg c)
  ... | no  _    = bg-≤ (fg d)

  ownMeet-left : ∀ a b → ownMeet a b ≤ a
  ownMeet-left conflict b        = record { eq = join-conflict-right b }
  ownMeet-left (fg c)   conflict = ≤-refl (fg c)
  ownMeet-left (fg c)   (fg d)   = fgMeet-left c d
  ownMeet-left (fg c)   bg       = bg-≤ (fg c)
  ownMeet-left bg       _        = bg-≤ bg

  ownMeet-right : ∀ a b → ownMeet a b ≤ b
  ownMeet-right conflict b        = ≤-refl b
  ownMeet-right (fg c)   conflict = fg-≤-conflict c
  ownMeet-right (fg c)   (fg d)   = fgMeet-right c d
  ownMeet-right (fg _)   bg       = bg-≤ bg
  ownMeet-right bg       b        = bg-≤ b

  conflict-≤ : ∀ {a} → conflict ≤ a → a ≡ conflict
  conflict-≤ record { eq = e } = sym e

  ownMeet-glb : ∀ {z a b} → z ≤ a → z ≤ b → z ≤ ownMeet a b
  ownMeet-glb {bg} _ _ = bg-≤ _
  ownMeet-glb {conflict} ha hb rewrite conflict-≤ ha | conflict-≤ hb = ≤-refl conflict
  ownMeet-glb {fg e} {bg} record { eq = () } _
  ownMeet-glb {fg e} {conflict} {b} _ hb = hb
  ownMeet-glb {fg e} {fg c} {bg} _ record { eq = () }
  ownMeet-glb {fg e} {fg c} {conflict} ha _ = ha
  ownMeet-glb {fg e} {fg c} {fg d} ha hb with fg-≤-fg ha | fg-≤-fg hb
  ... | refl | refl = subst (fg e ≤_) (sym (fgMeet-refl e)) (≤-refl (fg e))

  Grade : Set
  Grade = EvidenceForm × Own C

  GradeLe : Grade → Grade → Set
  GradeLe x y = (meet (proj₁ x) (proj₁ y) ≡ proj₁ x) × (proj₂ y ≤ proj₂ x)

  derive : Grade → Grade → Grade
  derive x y = meet (proj₁ x) (proj₁ y) , (proj₂ x ⊔ proj₂ y)

  gradeJoin : Grade → Grade → Grade
  gradeJoin x y = ejoin (proj₁ x) (proj₁ y) , ownMeet (proj₂ x) (proj₂ y)

  glb : ∀ x y → GradeLe (derive x y) x × GradeLe (derive x y) y ×
    (∀ z → GradeLe z x → GradeLe z y → GradeLe z (derive x y))
  glb (e₁ , o₁) (e₂ , o₂) =
    (≤-meet _ _ (subst (Nat._≤ rank e₁) (sym (rank-meet e₁ e₂)) (ℕP.m⊓n≤m (rank e₁) (rank e₂))) , ≤-join-left o₁ o₂) ,
    (≤-meet _ _ (subst (Nat._≤ rank e₂) (sym (rank-meet e₁ e₂)) (ℕP.m⊓n≤n (rank e₁) (rank e₂))) , ≤-join-right o₁ o₂) ,
    λ { (e₃ , o₃) (h₁ , h₂) (h₃ , h₄) →
      ≤-meet _ _ (subst (rank e₃ Nat.≤_) (sym (rank-meet e₁ e₂)) (ℕP.⊓-glb (meet-≤ _ _ h₁) (meet-≤ _ _ h₃))) ,
      join-least h₂ h₄ }

  gtrans : ∀ x y z → GradeLe x y → GradeLe y z → GradeLe x z
  gtrans (e₁ , _) (e₂ , _) (e₃ , _) (h₁ , h₂) (h₃ , h₄) =
    ≤-meet _ _ (ℕP.≤-trans (meet-≤ _ _ h₁) (meet-≤ _ _ h₃)) , ≤-trans h₄ h₂

  -- own.evidence_product_lattice: the product order is a partial order in which derive is the greatest lower bound
  -- and gradeJoin the least upper bound, so the product is a lattice; derive is monotone and acts by the evidence
  -- meet (EvidenceFormMeet.meet) on the first coordinate and the ownership join on the second.
  evidence-product-lattice :
    (∀ x → GradeLe x x) ×
    (∀ x y z → GradeLe x y → GradeLe y z → GradeLe x z) ×
    (∀ x y → GradeLe x y → GradeLe y x → x ≡ y) ×
    (∀ x y → GradeLe (derive x y) x × GradeLe (derive x y) y ×
       (∀ z → GradeLe z x → GradeLe z y → GradeLe z (derive x y))) ×
    (∀ x y → GradeLe x (gradeJoin x y) × GradeLe y (gradeJoin x y) ×
       (∀ z → GradeLe x z → GradeLe y z → GradeLe (gradeJoin x y) z)) ×
    (∀ x x′ y y′ → GradeLe x x′ → GradeLe y y′ → GradeLe (derive x y) (derive x′ y′)) ×
    (∀ x y → (proj₁ (derive x y) ≡ meet (proj₁ x) (proj₁ y)) × (proj₂ (derive x y) ≡ proj₂ x ⊔ proj₂ y))
  evidence-product-lattice =
    (λ { (e , o) → ≤-meet e e ℕP.≤-refl , ≤-refl o }) ,
    gtrans ,
    (λ { (e₁ , o₁) (e₂ , o₂) (h₁ , h₂) (h₃ , h₄) →
      cong₂ _,_ (rank-inj (ℕP.≤-antisym (meet-≤ _ _ h₁) (meet-≤ _ _ h₃))) (≤-antisym h₄ h₂) }) ,
    glb ,
    (λ { (e₁ , o₁) (e₂ , o₂) →
      (≤-meet _ _ (subst (rank e₁ Nat.≤_) (sym (rank-ejoin e₁ e₂)) (ℕP.m≤m⊔n (rank e₁) (rank e₂))) , ownMeet-left o₁ o₂) ,
      (≤-meet _ _ (subst (rank e₂ Nat.≤_) (sym (rank-ejoin e₁ e₂)) (ℕP.m≤n⊔m (rank e₁) (rank e₂))) , ownMeet-right o₁ o₂) ,
      λ { (e₃ , o₃) (h₁ , h₂) (h₃ , h₄) →
        ≤-meet _ _ (subst (Nat._≤ rank e₃) (sym (rank-ejoin e₁ e₂)) (ℕP.⊔-lub (meet-≤ _ _ h₁) (meet-≤ _ _ h₃))) ,
        ownMeet-glb h₂ h₄ } }) ,
    (λ x x′ y y′ hx hy → proj₂ (proj₂ (glb x′ y′)) (derive x y)
      (gtrans _ _ _ (proj₁ (glb x y)) hx) (gtrans _ _ _ (proj₁ (proj₂ (glb x y))) hy)) ,
    (λ x y → refl , refl)
