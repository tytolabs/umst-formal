-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- UMST-Formal: OwnershipFlow.agda
--
-- Twin of Lean/OwnershipFlow.lean and Coq/OwnershipFlow.v: the ownership order of design instances (bg below one
-- atom fg c per owner, conflict on top), its join laws, monotonicity of a dependency closure (Star of the standard
-- library), the assignment record update, and noninterference of a first-order labelled calculus (base values,
-- pairs, projections, a zero test and a strict let; no lambda abstraction) after Abadi, Banerjee, Heintze and
-- Riecke, A core calculus of dependency, POPL 1999. No postulate.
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
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (Dec; yes; no; ¬_)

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
