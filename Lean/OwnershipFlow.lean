-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
/-
  UMST-Formal: OwnershipFlow.lean

  The ownership order of design instances (FORMAL-OWNERSHIP-LATTICE-AND-NONINTERFERENCE). `Own C` holds
  Background (`bg`) at the bottom, one atom `fg c` per owner `c` of a decidable owner type, and a top `conflict`
  for two different atoms. The join is a semilattice operation with `bg` as its unit, and the order is the
  semilattice order `a ≤ b ↔ a ⊔ b = b`, so `bg ≤ fg c ≤ conflict` and two different atoms are incomparable.

  Four results rest on the order:
  * `dep_monotone`: in a dependency relation whose every edge `a → b` satisfies `own b ≤ own a`, every node in the
    reflexive-transitive closure of `a` has `own ≤ own a` (`Relation.ReflTransGen` of Mathlib). The proof uses no
    finiteness or acyclicity, so it holds for the finite acyclic crate graph in particular.
  * `assign_preserves_content_and_class`: an assignment record update changes the holder field only.
  * `noninterference`: a first-order labelled calculus in the style of Abadi, Banerjee, Heintze and Riecke, "A core
    calculus of dependency" (POPL 1999), restricted to base values, pairs, projections, a zero test and `let`
    (no lambda abstraction). A typing derivation assigns each term a label at least the join of the labels of the
    variables it reads; two environments that agree on every variable whose label is `≤ ℓ` evaluate a term typed at
    `ℓ` to equal results, refusals (stuck projections and additions) included. `let` is strict, so its label carries
    the label of the bound term: the refusal of the bound term is observable.
  * `noninterference_bg`: the case `ℓ = bg`: a Background term reads Background variables only.
  * `noninterference_lambda` (own.noninterference): the labelled lambda calculus of the four languages (naturals,
    add, pairs, projections, ifz, a strict let, abstraction with argument and latent labels, application), through
    the fundamental lemma of a logical relation over a denotational semantics.
  * `curry_to_background`, `noninterference_zero_information`, `background_feedback_extracts_no_work`,
    `evidence_product_lattice` and `label_inference_least`: the factorisation `x = x'(p)`, zero conditional information
    of a Background output about the Foreground inputs and its SecondLaw consequence (composed from
    ConditionalInformation, ClassicalDPI, ClassicalMeasurementCost and Process by key), the lattice of grades, and the
    least labelling of a dependency relation.

  Composed, not re-proved: `Own` with `conflict` as the revoked trust is an instance of the trust algebra
  `Crypto.Composability.Spec`, and `own_trust_algebra` reads `Crypto.Composability.TrustAlgebra` at it.

  Zero `axiom`, zero `sorry`. The order is a Definition on labels; the SecondLaw predicate does not enter it.
-/
import Mathlib.Logic.Relation
import Crypto.Composability
import ConditionalInformation
import Process

namespace UMST.OwnershipFlow

/-- The ownership grade: Background, one Foreground atom per owner, and the top `conflict` (a refusal). -/
inductive Own (C : Type) where
  | bg : Own C
  | fg : C → Own C
  | conflict : Own C
  deriving DecidableEq, Repr

section Lattice

variable {C : Type} [DecidableEq C]

/-- The join: `bg` is the unit, an atom joined with itself is itself, two different atoms join to `conflict`, and
`conflict` absorbs. -/
def join : Own C → Own C → Own C
  | .bg, b => b
  | .fg c, .bg => .fg c
  | .fg c, .fg d => if c = d then .fg c else .conflict
  | .fg _, .conflict => .conflict
  | .conflict, _ => .conflict

/-- The semilattice order: `le a b` is the equation `join a b = b`. -/
notation:50 "le " a:max b:max => join a b = b

/-- **own.join_idempotent**: `a ⊔ a = a`. -/
theorem join_idempotent (a : Own C) : join a a = a := by
  cases a <;> simp [join]

/-- **own.join_commutative**: `a ⊔ b = b ⊔ a`. -/
theorem join_commutative (a b : Own C) : join a b = join b a := by
  cases a <;> cases b <;> simp only [join]
  case fg.fg c d =>
    by_cases h : c = d
    · subst h; rfl
    · simp [h, Ne.symm h]

/-- **own.join_associative**: `(a ⊔ b) ⊔ c = a ⊔ (b ⊔ c)`. -/
theorem join_associative (a b c : Own C) : join (join a b) c = join a (join b c) := by
  cases a <;> cases b <;> cases c <;> simp only [join]
  case fg.fg.bg x y => by_cases h : x = y <;> simp [h, join]
  case fg.fg.conflict x y => by_cases h : x = y <;> simp [h, join]
  case fg.fg.fg x y z =>
    by_cases hxy : x = y
    · subst hxy
      by_cases hxz : x = z
      · subst hxz; simp [join]
      · simp [join, hxz]
    · by_cases hyz : y = z
      · subst hyz; simp [join, hxy]
      · simp [join, hxy, hyz]

/-- **own.bg_unit**: `bg` is a two-sided unit of the join. -/
theorem bg_unit (a : Own C) : join .bg a = a ∧ join a .bg = a := by
  cases a <;> simp [join]

/-- **own.cross_owner_join_top**: two different owners' atoms join to `conflict`. -/
theorem cross_owner_join_top {c d : C} (h : c ≠ d) : join (.fg c) (.fg d) = (.conflict : Own C) := by
  simp [join, h]

/-- **own.le_trans**: the order is transitive. -/
theorem le_trans {a b c : Own C} (hab : le a b) (hbc : le b c) : le a c := by
  calc join a c = join a (join b c) := by rw [hbc]
    _ = join (join a b) c := (join_associative a b c).symm
    _ = c := by rw [hab, hbc]

/-- **own.le_antisymm**: the order is antisymmetric. -/
theorem le_antisymm {a b : Own C} (hab : le a b) (hba : le b a) : a = b := by
  rw [← hab, join_commutative, hba]

/-- **own.le_join_left**: the join is an upper bound of its left argument. -/
theorem le_join_left (a b : Own C) : le a (join a b) := by
  rw [← join_associative, join_idempotent]

/-- **own.le_join_right**: the join is an upper bound of its right argument. -/
theorem le_join_right (a b : Own C) : le b (join a b) := by
  rw [join_commutative a b]; exact le_join_left b a

/-- **own.join_least**: the join is the least upper bound. -/
theorem join_least {a b c : Own C} (hac : le a c) (hbc : le b c) : le (join a b) c := by
  rw [join_associative, hbc, hac]

/-- **own.join_monotone**: the join is monotone in both arguments. -/
theorem join_monotone {a a' b b' : Own C} (ha : le a a') (hb : le b b') : le (join a b) (join a' b') :=
  join_least (le_trans ha (le_join_left a' b')) (le_trans hb (le_join_right a' b'))

/-- **own.order_chain**: the stated order `bg ≤ fg c ≤ conflict`, with `conflict` below no atom. -/
theorem order_chain (c : C) : le .bg (.fg c) ∧ le (.fg c) (.conflict : Own C) ∧ ¬ le (.conflict : Own C) (.fg c) :=
  ⟨rfl, rfl, by simp [join]⟩

/-- `Own` is a trust algebra of `Crypto.Composability` (the L-S4 trust algebra that egoff's `TrustGate` consumes):
the join composes, and `conflict` is the revoked trust that absorbs every composition, so a Conflict is a refusal
that no later join undoes. -/
def ownTrustAlgebra (C : Type) [DecidableEq C] : Crypto.Composability.Spec where
  Trust := Own C
  Authority := Unit
  compose := join
  revoke := fun _ _ => .conflict
  revoked := fun _ => .conflict
  compose_assoc := join_associative
  revoke_absorb_left := fun _ T => by cases T <;> rfl

/-- **own.trust_algebra**: the trust-algebra laws of `Crypto.Composability.TrustAlgebra`, read at the ownership
grade. -/
theorem own_trust_algebra (a b c : Own C) :
    join (join a b) c = join a (join b c) ∧ ∀ T : Own C, join T .conflict = .conflict :=
  Crypto.Composability.TrustAlgebra (ownTrustAlgebra C) a b c ()

end Lattice

section Dependency

variable {C : Type} [DecidableEq C] {N : Type}

/-- **own.dep_monotone**: when every edge `a → b` of `E` satisfies `own b ≤ own a`, every node reachable from `a` has
`own ≤ own a`. -/
theorem dep_monotone (E : N → N → Prop) (own : N → Own C)
    (hE : ∀ a b, E a b → le (own b) (own a)) {a b : N} (h : Relation.ReflTransGen E a b) :
    le (own b) (own a) := by
  induction h with
  | refl => exact join_idempotent _
  | tail _ hbc ih => exact le_trans (hE _ _ hbc) ih

/-- **own.dep_no_cross_owner**: no atom of another owner lies in the closure of an owner's node. -/
theorem dep_no_cross_owner (E : N → N → Prop) (own : N → Own C)
    (hE : ∀ a b, E a b → le (own b) (own a)) {a b : N} {c d : C}
    (ha : own a = .fg c) (hb : own b = .fg d) (hcd : d ≠ c) (h : Relation.ReflTransGen E a b) : False := by
  have hle := dep_monotone E own hE h
  rw [ha, hb] at hle
  by_cases e : d = c
  · exact hcd e
  · simp [join, e] at hle

/-- **own.dep_bg_closure**: a Background node reaches Background nodes only. -/
theorem dep_bg_closure (E : N → N → Prop) (own : N → Own C)
    (hE : ∀ a b, E a b → le (own b) (own a)) {a b : N}
    (ha : own a = .bg) (h : Relation.ReflTransGen E a b) : own b = .bg := by
  have hle := dep_monotone E own hE h
  rw [ha] at hle
  revert hle; cases own b <;> simp [join]

end Dependency

/-- A witness graph: a Background solver (0) and kernel (2), and a client instance (1) of owner 7 that depends on
both. Every edge points from a node to one no higher in the order. -/
inductive WitnessEdge : Nat → Nat → Prop
  | client_on_solver : WitnessEdge 1 0
  | client_on_kernel : WitnessEdge 1 2
  | solver_on_kernel : WitnessEdge 0 2

def witnessOwn : Nat → Own Nat
  | 1 => .fg 7
  | _ => .bg

/-- **own.witness_edges_monotone** -/
theorem witness_edges_monotone : ∀ a b, WitnessEdge a b → le (witnessOwn b) (witnessOwn a) := by
  intro a b h
  cases h <;> rfl

/-- **own.witness_solver_closure_bg** -/
theorem witness_solver_closure_bg {b : Nat} (h : Relation.ReflTransGen WitnessEdge 0 b) :
    witnessOwn b = .bg :=
  dep_bg_closure WitnessEdge witnessOwn witness_edges_monotone (a := 0) rfl h

section Assignment

/-- An assignment record: a content digest, an ownership class and a holder. -/
structure Assignment (D H C : Type) where
  content : D
  cls : Own C
  holder : H

/-- Assigning a record to a new holder is a record update of the holder field. -/
def assign {D H C : Type} (r : Assignment D H C) (h : H) : Assignment D H C := { r with holder := h }

/-- **own.assign_preserves_content_and_class**: an assignment changes the holder only. -/
theorem assign_preserves_content_and_class {D H C : Type} (r : Assignment D H C) (h : H) :
    (assign r h).content = r.content ∧ (assign r h).cls = r.cls ∧ (assign r h).holder = h :=
  ⟨rfl, rfl, rfl⟩

end Assignment

section Calculus

/-- Values: naturals and pairs. -/
inductive Val where
  | nat : Nat → Val
  | pair : Val → Val → Val
  deriving DecidableEq, Repr

/-- Terms with de Bruijn variables. -/
inductive Term where
  | var : Nat → Term
  | lit : Nat → Term
  | add : Term → Term → Term
  | pair : Term → Term → Term
  | fst : Term → Term
  | snd : Term → Term
  | ifz : Term → Term → Term → Term
  | letIn : Term → Term → Term

/-- Extension of a de Bruijn context or environment by one binder. -/
def extend {α : Type} (x : α) (f : Nat → α) : Nat → α
  | 0 => x
  | n + 1 => f n

def addV : Option Val → Option Val → Option Val
  | some (.nat m), some (.nat n) => some (.nat (m + n))
  | _, _ => none

def pairV : Option Val → Option Val → Option Val
  | some u, some v => some (.pair u v)
  | _, _ => none

def fstV : Option Val → Option Val
  | some (.pair u _) => some u
  | _ => none

def sndV : Option Val → Option Val
  | some (.pair _ v) => some v
  | _ => none

def ifzV : Option Val → Option Val → Option Val → Option Val
  | some (.nat 0), a, _ => a
  | some (.nat (_ + 1)), _, b => b
  | _, _, _ => none

/-- Environment-based evaluation; `none` is the typed refusal of a stuck term. -/
def eval : (Nat → Val) → Term → Option Val
  | ρ, .var i => some (ρ i)
  | _, .lit n => some (.nat n)
  | ρ, .add a b => addV (eval ρ a) (eval ρ b)
  | ρ, .pair a b => pairV (eval ρ a) (eval ρ b)
  | ρ, .fst a => fstV (eval ρ a)
  | ρ, .snd a => sndV (eval ρ a)
  | ρ, .ifz c a b => ifzV (eval ρ c) (eval ρ a) (eval ρ b)
  | ρ, .letIn a b =>
    match eval ρ a with
    | some v => eval (extend v ρ) b
    | none => none

variable {C : Type} [DecidableEq C]

/-- The labelling judgment: `Γ` labels each variable; a term's label is at least the join of the labels it reads. -/
inductive HasLabel : (Nat → Own C) → Term → Own C → Prop
  | var {Γ i} : HasLabel Γ (.var i) (Γ i)
  | lit {Γ n} : HasLabel Γ (.lit n) .bg
  | add {Γ a b l₁ l₂} : HasLabel Γ a l₁ → HasLabel Γ b l₂ → HasLabel Γ (.add a b) (join l₁ l₂)
  | pair {Γ a b l₁ l₂} : HasLabel Γ a l₁ → HasLabel Γ b l₂ → HasLabel Γ (.pair a b) (join l₁ l₂)
  | fst {Γ a l} : HasLabel Γ a l → HasLabel Γ (.fst a) l
  | snd {Γ a l} : HasLabel Γ a l → HasLabel Γ (.snd a) l
  | ifz {Γ c a b l₀ l₁ l₂} : HasLabel Γ c l₀ → HasLabel Γ a l₁ → HasLabel Γ b l₂ →
      HasLabel Γ (.ifz c a b) (join l₀ (join l₁ l₂))
  | letIn {Γ a b l₁ l₂} : HasLabel Γ a l₁ → HasLabel (extend l₁ Γ) b l₂ → HasLabel Γ (.letIn a b) (join l₁ l₂)
  | sub {Γ t l l'} : HasLabel Γ t l → le l l' → HasLabel Γ t l'

/-- **own.noninterference_first_order**: a term of the first-order calculus typed at `l` evaluates to equal results,
refusals included, under two environments that agree on every variable whose label is at most `l`. Proved by
induction on the typing derivation. -/
theorem noninterference {Γ : Nat → Own C} {t : Term} {l : Own C} (h : HasLabel Γ t l) :
    ∀ ρ₁ ρ₂, (∀ x, le (Γ x) l → ρ₁ x = ρ₂ x) → eval ρ₁ t = eval ρ₂ t := by
  have mono : ∀ {Γ : Nat → Own C} {l l' : Own C} {ρ₁ ρ₂ : Nat → Val}, (∀ x, le (Γ x) l' → ρ₁ x = ρ₂ x) →
      le l l' → ∀ x, le (Γ x) l → ρ₁ x = ρ₂ x :=
    fun h hl x hx => h x (le_trans hx hl)
  induction h with
  | var => intro ρ₁ ρ₂ hag; simp only [eval]; rw [hag _ (join_idempotent _)]
  | lit => intro _ _ _; rfl
  | add _ _ iha ihb =>
    intro ρ₁ ρ₂ hag; simp only [eval]
    rw [iha ρ₁ ρ₂ (mono hag (le_join_left _ _)), ihb ρ₁ ρ₂ (mono hag (le_join_right _ _))]
  | pair _ _ iha ihb =>
    intro ρ₁ ρ₂ hag; simp only [eval]
    rw [iha ρ₁ ρ₂ (mono hag (le_join_left _ _)), ihb ρ₁ ρ₂ (mono hag (le_join_right _ _))]
  | fst _ iha => intro ρ₁ ρ₂ hag; simp only [eval]; rw [iha ρ₁ ρ₂ hag]
  | snd _ iha => intro ρ₁ ρ₂ hag; simp only [eval]; rw [iha ρ₁ ρ₂ hag]
  | ifz _ _ _ ihc iha ihb =>
    intro ρ₁ ρ₂ hag; simp only [eval]
    rw [ihc ρ₁ ρ₂ (mono hag (le_join_left _ _)),
      iha ρ₁ ρ₂ (mono hag (le_trans (le_join_left _ _) (le_join_right _ _))),
      ihb ρ₁ ρ₂ (mono hag (le_trans (le_join_right _ _) (le_join_right _ _)))]
  | @letIn Γ a b l₁ l₂ _ _ iha ihb =>
    intro ρ₁ ρ₂ hag
    simp only [eval]
    rw [iha ρ₁ ρ₂ (mono hag (le_join_left _ _))]
    cases eval ρ₂ a with
    | none => rfl
    | some v =>
      apply ihb
      intro x hx
      cases x with
      | zero => rfl
      | succ n => exact hag n (le_trans hx (le_join_right _ _))
  | sub _ hll' ih => intro ρ₁ ρ₂ hag; exact ih ρ₁ ρ₂ (mono hag hll')

/-- **own.noninterference_first_order_bg**: the case `l = bg`: a Background term depends on Background variables
only. -/
theorem noninterference_bg {Γ : Nat → Own C} {t : Term} (h : HasLabel Γ t .bg) (ρ₁ ρ₂ : Nat → Val)
    (hag : ∀ x, Γ x = .bg → ρ₁ x = ρ₂ x) : eval ρ₁ t = eval ρ₂ t :=
  noninterference h ρ₁ ρ₂ (fun x hx => hag x (by revert hx; cases Γ x <;> simp [join]))

end Calculus

section Lambda

/-! ### The labelled lambda calculus

Shapes carry labels: a function shape `arr s₁ ℓa s₂ ℓr` names the label `ℓa` its argument may carry and the latent
label `ℓr` of its result. Terms are intrinsically shaped over a context of labelled entries, and evaluation is a
total denotational semantics. The labelling judgment `Lab` gives `lam` the label `bg` (building a closure reads
nothing), an application the join of the latent label and the function's own label, and a strict `let` the join of
the bound term's label and the body's. -/

/-- Shapes: naturals, products, and functions with an argument label and a latent result label. -/
inductive Ty (C : Type) where
  | nat : Ty C
  | prod : Ty C → Ty C → Ty C
  | arr : Ty C → Own C → Ty C → Own C → Ty C

variable {C : Type}

@[reducible] def Ty.denote : Ty C → Type
  | .nat => Nat
  | .prod a b => a.denote × b.denote
  | .arr a _ b _ => a.denote → b.denote

/-- A variable: a position of a labelled context whose entry is `e`. -/
inductive Var : List (Ty C × Own C) → Ty C × Own C → Type
  | here {Γ e} : Var (e :: Γ) e
  | there {Γ e e'} : Var Γ e → Var (e' :: Γ) e

/-- Intrinsically shaped terms. -/
inductive Tm : List (Ty C × Own C) → Ty C → Type
  | var {Γ s ℓ} : Var Γ (s, ℓ) → Tm Γ s
  | lit {Γ} : Nat → Tm Γ .nat
  | add {Γ} : Tm Γ .nat → Tm Γ .nat → Tm Γ .nat
  | pair {Γ s₁ s₂} : Tm Γ s₁ → Tm Γ s₂ → Tm Γ (.prod s₁ s₂)
  | fst {Γ s₁ s₂} : Tm Γ (.prod s₁ s₂) → Tm Γ s₁
  | snd {Γ s₁ s₂} : Tm Γ (.prod s₁ s₂) → Tm Γ s₂
  | ifz {Γ s} : Tm Γ .nat → Tm Γ s → Tm Γ s → Tm Γ s
  | lam {Γ s₁ ℓa s₂ ℓr} : Tm ((s₁, ℓa) :: Γ) s₂ → Tm Γ (.arr s₁ ℓa s₂ ℓr)
  | app {Γ s₁ ℓa s₂ ℓr} : Tm Γ (.arr s₁ ℓa s₂ ℓr) → Tm Γ s₁ → Tm Γ s₂
  | letE {Γ s₁ ℓ s₂} : Tm Γ s₁ → Tm ((s₁, ℓ) :: Γ) s₂ → Tm Γ s₂

/-- An environment: one value of each entry's shape. -/
@[reducible] def Env : List (Ty C × Own C) → Type
  | [] => Unit
  | e :: Γ => e.1.denote × Env Γ

def Var.lookup : {Γ : List (Ty C × Own C)} → {e : Ty C × Own C} → Var Γ e → Env Γ → e.1.denote
  | _, _, .here, ρ => ρ.1
  | _, _, .there x, ρ => x.lookup ρ.2

def ifzN {α : Type} : Nat → α → α → α
  | 0, a, _ => a
  | _ + 1, _, b => b

/-- The denotational semantics of a term in an environment. -/
def Tm.eval : {Γ : List (Ty C × Own C)} → {s : Ty C} → Tm Γ s → Env Γ → s.denote
  | _, _, .var x, ρ => x.lookup ρ
  | _, _, .lit n, _ => n
  | _, _, .add a b, ρ => (a.eval ρ : Nat) + (b.eval ρ : Nat)
  | _, _, .pair a b, ρ => (a.eval ρ, b.eval ρ)
  | _, _, .fst a, ρ => (a.eval ρ).1
  | _, _, .snd a, ρ => (a.eval ρ).2
  | _, _, .ifz c a b, ρ => ifzN (c.eval ρ) (a.eval ρ) (b.eval ρ)
  | _, _, .lam b, ρ => fun v => b.eval (v, ρ)
  | _, _, .app f x, ρ => f.eval ρ (x.eval ρ)
  | _, _, .letE a b, ρ => b.eval (a.eval ρ, ρ)

variable [DecidableEq C]

/-- The labelling judgment of the lambda calculus; derivations are data, as in the Agda twin, so that the
proof-relevant logical relation can be built by recursion on them. -/
inductive Lab : {Γ : List (Ty C × Own C)} → {s : Ty C} → Tm Γ s → Own C → Type
  | var {Γ s ℓ} (x : Var Γ (s, ℓ)) : Lab (.var x) ℓ
  | lit {Γ n} : Lab (Γ := Γ) (.lit n) .bg
  | add {Γ} {a b : Tm Γ .nat} {l₁ l₂} : Lab a l₁ → Lab b l₂ → Lab (.add a b) (join l₁ l₂)
  | pair {Γ s₁ s₂} {a : Tm Γ s₁} {b : Tm Γ s₂} {l₁ l₂} : Lab a l₁ → Lab b l₂ → Lab (.pair a b) (join l₁ l₂)
  | fst {Γ s₁ s₂} {a : Tm Γ (.prod s₁ s₂)} {l} : Lab a l → Lab (.fst a) l
  | snd {Γ s₁ s₂} {a : Tm Γ (.prod s₁ s₂)} {l} : Lab a l → Lab (.snd a) l
  | ifz {Γ s} {c : Tm Γ .nat} {a b : Tm Γ s} {l₀ l₁ l₂} : Lab c l₀ → Lab a l₁ → Lab b l₂ →
      Lab (.ifz c a b) (join l₀ (join l₁ l₂))
  | lam {Γ s₁ ℓa s₂ ℓr} {b : Tm ((s₁, ℓa) :: Γ) s₂} : Lab b ℓr → Lab (Tm.lam (ℓr := ℓr) b) .bg
  | app {Γ s₁ ℓa s₂ ℓr} {f : Tm Γ (.arr s₁ ℓa s₂ ℓr)} {x : Tm Γ s₁} {lf lx} :
      Lab f lf → Lab x lx → le lx ℓa → Lab (.app f x) (join ℓr lf)
  | letE {Γ s₁ ℓ s₂} {a : Tm Γ s₁} {b : Tm ((s₁, ℓ) :: Γ) s₂} {l₂} : Lab a ℓ → Lab b l₂ → Lab (.letE a b) (join ℓ l₂)
  | sub {Γ s} {t : Tm Γ s} {l l'} : Lab t l → le l l' → Lab t l'

/-- Ground shapes: naturals and products of ground shapes. -/
inductive Ground : Ty C → Type
  | nat : Ground .nat
  | prod {a b : Ty C} : Ground a → Ground b → Ground (.prod a b)

/-- A context of ground entries. -/
inductive GroundCtx : List (Ty C × Own C) → Type
  | nil : GroundCtx []
  | cons {e : Ty C × Own C} {Γ : List (Ty C × Own C)} : Ground e.1 → GroundCtx Γ → GroundCtx (e :: Γ)

/-- Agreement of two environments on every variable whose label is at most `l`. -/
inductive LAgree (l : Own C) : (Γ : List (Ty C × Own C)) → Env Γ → Env Γ → Type
  | nil : LAgree l [] () ()
  | cons {e : Ty C × Own C} {Γ : List (Ty C × Own C)} {v w : e.1.denote} {ρ ρ' : Env Γ} :
      (le e.2 l → v = w) → LAgree l Γ ρ ρ' → LAgree l (e :: Γ) (v, ρ) (w, ρ')

/-- The logical relation at observer `o`, proof-relevant as in the Agda twin: equal naturals, related components,
and functions that map related arguments (at the argument label) to related results (at the latent label). -/
def VRel (o : Own C) : (s : Ty C) → s.denote → s.denote → Type
  | .nat, a, b => PLift (a = b)
  | .prod s₁ s₂, a, b => VRel o s₁ a.1 b.1 × VRel o s₂ a.2 b.2
  | .arr s₁ ℓa s₂ ℓr, f, g => ∀ v w, (le ℓa o → VRel o s₁ v w) → le ℓr o → VRel o s₂ (f v) (g w)

def EnvRel (o : Own C) : (Γ : List (Ty C × Own C)) → Env Γ → Env Γ → Type
  | [], _, _ => PUnit
  | e :: Γ, ρ, ρ' => (le e.2 o → VRel o e.1 ρ.1 ρ'.1) × EnvRel o Γ ρ.2 ρ'.2

def Var.lookupRel (o : Own C) : {Γ : List (Ty C × Own C)} → {e : Ty C × Own C} → (x : Var Γ e) →
    {ρ₁ ρ₂ : Env Γ} → EnvRel o Γ ρ₁ ρ₂ → le e.2 o → VRel o e.1 (x.lookup ρ₁) (x.lookup ρ₂)
  | _, _, .here, _, _, h => h.1
  | _, _, .there x, _, _, h => x.lookupRel o h.2

/-- The fundamental lemma of the logical relation, by recursion on the labelling derivation. -/
def Lab.fundamental (o : Own C) : {Γ : List (Ty C × Own C)} → {s : Ty C} → {t : Tm Γ s} → {l : Own C} →
    Lab t l → (ρ₁ ρ₂ : Env Γ) → EnvRel o Γ ρ₁ ρ₂ → le l o → VRel o s (t.eval ρ₁) (t.eval ρ₂)
  | _, _, _, _, .var x, _, _, hρ, hl => x.lookupRel o hρ hl
  | _, _, _, _, .lit, _, _, _, _ => ⟨rfl⟩
  | _, _, _, _, .add ha hb, ρ₁, ρ₂, hρ, hl =>
    ⟨congrArg₂ (· + ·) (ha.fundamental o ρ₁ ρ₂ hρ (le_trans (le_join_left _ _) hl)).down
      (hb.fundamental o ρ₁ ρ₂ hρ (le_trans (le_join_right _ _) hl)).down⟩
  | _, _, _, _, .pair ha hb, ρ₁, ρ₂, hρ, hl =>
    (ha.fundamental o ρ₁ ρ₂ hρ (le_trans (le_join_left _ _) hl),
      hb.fundamental o ρ₁ ρ₂ hρ (le_trans (le_join_right _ _) hl))
  | _, _, _, _, .fst ha, ρ₁, ρ₂, hρ, hl => (ha.fundamental o ρ₁ ρ₂ hρ hl).1
  | _, _, _, _, .snd ha, ρ₁, ρ₂, hρ, hl => (ha.fundamental o ρ₁ ρ₂ hρ hl).2
  | _, s, _, _, .ifz (c := c) (a := a) (b := b) (l₀ := l₀) (l₁ := l₁) (l₂ := l₂) hc ha hb, ρ₁, ρ₂, hρ, hl => by
    have e : c.eval ρ₁ = c.eval ρ₂ := (hc.fundamental o ρ₁ ρ₂ hρ (le_trans (le_join_left _ _) hl)).down
    show VRel o s (ifzN (c.eval ρ₁) (a.eval ρ₁) (b.eval ρ₁)) (ifzN (c.eval ρ₂) (a.eval ρ₂) (b.eval ρ₂))
    rw [e]
    cases (c.eval ρ₂ : Nat) with
    | zero => exact ha.fundamental o ρ₁ ρ₂ hρ (le_trans (le_trans (le_join_left l₁ l₂) (le_join_right l₀ _)) hl)
    | succ _ => exact hb.fundamental o ρ₁ ρ₂ hρ (le_trans (le_trans (le_join_right l₁ l₂) (le_join_right l₀ _)) hl)
  | _, _, _, _, .lam hb, ρ₁, ρ₂, hρ, _ => fun v w hvw hr => hb.fundamental o (v, ρ₁) (w, ρ₂) (hvw, hρ) hr
  | _, _, _, _, .app hf hx hlx, ρ₁, ρ₂, hρ, hl =>
    hf.fundamental o ρ₁ ρ₂ hρ (le_trans (le_join_right _ _) hl) _ _
      (fun ha => hx.fundamental o ρ₁ ρ₂ hρ (le_trans hlx ha)) (le_trans (le_join_left _ _) hl)
  | _, _, _, _, .letE ha hb, ρ₁, ρ₂, hρ, hl =>
    hb.fundamental o (_, ρ₁) (_, ρ₂) (fun h => ha.fundamental o ρ₁ ρ₂ hρ h, hρ) (le_trans (le_join_right _ _) hl)
  | _, _, _, _, .sub h hll', ρ₁, ρ₂, hρ, hl => h.fundamental o ρ₁ ρ₂ hρ (le_trans hll' hl)

def Ground.ofEq (o : Own C) : {s : Ty C} → Ground s → (v w : s.denote) → v = w → VRel o s v w
  | _, .nat, _, _, e => ⟨e⟩
  | _, .prod ga gb, v, w, e => (ga.ofEq o v.1 w.1 (congrArg Prod.fst e), gb.ofEq o v.2 w.2 (congrArg Prod.snd e))

def LAgree.envRel (l : Own C) : {Γ : List (Ty C × Own C)} → GroundCtx Γ → {ρ₁ ρ₂ : Env Γ} →
    LAgree l Γ ρ₁ ρ₂ → EnvRel l Γ ρ₁ ρ₂
  | _, .nil, _, _, .nil => PUnit.unit
  | _, .cons g gs, _, _, .cons h hs => (fun hl => g.ofEq l _ _ (h hl), hs.envRel l gs)

/-- **own.noninterference**: in the labelled lambda calculus, a term of ground shape labelled `l`, over a context of
ground entries, evaluates to equal results under two environments that agree on every variable whose label is at
most `l`. Functions occur inside the term; the proof is the fundamental lemma of the logical relation `VRel`. -/
theorem noninterference_lambda {Γ : List (Ty C × Own C)} {s : Ty C} {t : Tm Γ s} {l : Own C} (h : Lab t l)
    (hs : Ground s) (hΓ : GroundCtx Γ) (ρ₁ ρ₂ : Env Γ) (hag : LAgree l Γ ρ₁ ρ₂) : t.eval ρ₁ = t.eval ρ₂ :=
  toEq l hs _ _ (h.fundamental l ρ₁ ρ₂ (hag.envRel l hΓ) (join_idempotent l))
where
  /-- At a ground shape, related values are equal. -/
  toEq (o : Own C) : {s : Ty C} → Ground s → (v w : s.denote) → VRel o s v w → v = w
    | _, .nat, _, _, r => r.down
    | _, .prod ga gb, v, w, r => Prod.ext (toEq o ga v.1 w.1 r.1) (toEq o gb v.2 w.2 r.2)

end Lambda

section Curry

variable {C : Type} [DecidableEq C]

/-- **own.curry_to_background**: if the context extended by a parameter `p` at `Fg c` labels `t` at `l`, the context
labels the abstraction `λp. t` at Background, with argument label `Fg c` and latent label `l`; applying it to any
term `p` labelled at most `Fg c` is labelled `l` again and evaluates to `t` at the value of `p`. This is the curry
isomorphism `Hom(P × X, A) ≅ Hom(X, A^P)` as a typing theorem, the soundness of the upstream factorisation
`x = x'(p)`: the function `x'` is Background and the Foreground enters only as its argument. The `lam` rule asks
nothing of `Γ`, so the theorem holds for every context, in particular for one whose every variable is Background. -/
theorem curry_to_background {Γ : List (Ty C × Own C)} {s₁ s₂ : Ty C} {c : C} {l : Own C}
    {t : Tm ((s₁, .fg c) :: Γ) s₂} (h : Lab t l) :
    Nonempty (Lab (Tm.lam (ℓr := l) t) .bg) ∧
      ∀ {p : Tm Γ s₁} {lp : Own C}, Lab p lp → le lp (.fg c) →
        Nonempty (Lab (Tm.app (Tm.lam (ℓr := l) t) p) l) ∧
          ∀ ρ : Env Γ, (Tm.app (Tm.lam (ℓr := l) t) p).eval ρ = t.eval (p.eval ρ, ρ) :=
  ⟨⟨Lab.lam h⟩, fun {p} {_} hp hlp =>
    ⟨⟨cast (congrArg (Lab (Tm.app (Tm.lam (ℓr := l) t) p)) (bg_unit l).2) (Lab.app (Lab.lam h) hp hlp)⟩,
      fun _ => rfl⟩⟩

end Curry

section Information

open UMST.LandauerLaw UMST.InfoTheory UMST.InfoTheory.JointDist

variable {C : Type} [DecidableEq C]

/-- The joint of the Foreground inputs `X` with the history `(Y₁, Y₂)` of the Background inputs `Y₁` and the output
`Y₂ = out X Y₁` of a term: the pushforward of `K` along `(x, y) ↦ (x, (y, out x y))`. -/
noncomputable def outputHistory {nF nB nO : ℕ} (K : JointDist nF nB) (out : Fin nF → Fin nB → Fin nO) :
    JointDist nF (nB * nO) where
  mass xh := ∑ y ∈ Finset.univ.filter (fun y => UMST.ConditionalInformation.withReadout (out xh.1) y = xh.2),
    K.mass (xh.1, y)
  nonneg := fun xh => Finset.sum_nonneg fun y _ => K.nonneg (xh.1, y)
  sumOne := by
    rw [Fintype.sum_prod_type]
    have h : ∀ i : Fin nF, ∑ c : Fin (nB * nO), ∑ y ∈ Finset.univ.filter
        (fun y => UMST.ConditionalInformation.withReadout (out i) y = c), K.mass (i, y) = ∑ y, K.mass (i, y) :=
      fun i => Finset.sum_fiberwise Finset.univ (UMST.ConditionalInformation.withReadout (out i))
        (fun y => K.mass (i, y))
    simp only [h]
    rw [← Fintype.sum_prod_type (f := fun xy : Fin nF × Fin nB => K.mass xy)]
    exact K.sumOne

/-- The joint of the Foreground inputs `X` with the output `out X Y₁` alone. -/
noncomputable def outputJoint {nF nB nO : ℕ} (K : JointDist nF nB) (out : Fin nF → Fin nB → Fin nO) :
    JointDist nF nO where
  mass xc := ∑ y ∈ Finset.univ.filter (fun y => out xc.1 y = xc.2), K.mass (xc.1, y)
  nonneg := fun xc => Finset.sum_nonneg fun y _ => K.nonneg (xc.1, y)
  sumOne := by
    rw [Fintype.sum_prod_type]
    have h : ∀ i : Fin nF, ∑ c : Fin nO, ∑ y ∈ Finset.univ.filter (fun y => out i y = c), K.mass (i, y) =
        ∑ y, K.mass (i, y) :=
      fun i => Finset.sum_fiberwise Finset.univ (out i) (fun y => K.mass (i, y))
    simp only [h]
    rw [← Fintype.sum_prod_type (f := fun xy : Fin nF × Fin nB => K.mass xy)]
    exact K.sumOne

/-- **own.noninterference_zero_information**: for a term of ground shape labelled Background over a context of ground
entries, environments built from Foreground inputs `x : Fin nF` and Background inputs `y : Fin nB` that agree on
every Background variable whenever `y` agrees, and any finite readout `obs` of the output:
* for every finite joint `K` of the inputs, the conditional mutual information between the Foreground inputs and the
  output given the Background inputs is `I(X; Y₂ | Y₁) = 0`, so its measurement-cost lower bound
  `I · k_B T` (nats; `k_B T ln 2` per bit) is zero (`conditionalInformation.readout_conditional_zero`: by
  own.noninterference the output is a readout of the Background inputs);
* when the inputs are independent (`K = p ⊗ q`), the mutual information between the Foreground inputs and the output
  is zero and so is its measurement-energy lower bound (`dpi.mutualInformation_summary_le`,
  `conditionalInformation.mutualInformation_nonneg`, `classicalMeasurementCost.zero_info_zero_energy`).
Regime: finite alphabets and finite joint distributions; `T` is any bath temperature. -/
theorem noninterference_zero_information {nF nB nO : ℕ} {Γ : List (Ty C × Own C)} {s : Ty C} {t : Tm Γ s}
    (h : Lab t .bg) (hs : Ground s) (hΓ : GroundCtx Γ) (env : Fin nF → Fin nB → Env Γ)
    (hbg : ∀ x x' y, LAgree .bg Γ (env x y) (env x' y)) (obs : s.denote → Fin nO) (T : ℝ) :
    (∀ K : JointDist nF nB,
      UMST.ConditionalInformation.conditionalMutualInformation
          (outputHistory K (fun x y => obs (t.eval (env x y)))) = 0 ∧
        UMST.ConditionalInformation.conditionalMutualInformation
          (outputHistory K (fun x y => obs (t.eval (env x y)))) * (kB * T) = 0) ∧
    (∀ (p : ProbDist nF) (q : ProbDist nB),
      mutualInformation (outputJoint (productJoint p q) (fun x y => obs (t.eval (env x y)))) = 0 ∧
        UMST.ClassicalMeasurementCost.measurementEnergyLowerBound T
          (outputJoint (productJoint p q) (fun x y => obs (t.eval (env x y)))) = 0) := by
  have hout : ∀ x x' y, obs (t.eval (env x y)) = obs (t.eval (env x' y)) := fun x x' y =>
    congrArg obs (noninterference_lambda h hs hΓ _ _ (hbg x x' y))
  have ext : ∀ {m : ℕ} {J K : JointDist nF m}, J.mass = K.mass → J = K := by
    intro m J K e; cases J; cases K; simp only at e; subst e; rfl
  have pos : ∀ K : JointDist nF nB, 0 < nF := by
    intro K
    rcases Nat.eq_zero_or_pos nF with e | e
    · subst e; have := K.sumOne; simp at this
    · exact e
  refine ⟨fun K => ?_, fun p q => ?_⟩
  · let x₀ : Fin nF := ⟨0, pos K⟩
    have hJ : outputHistory K (fun x y => obs (t.eval (env x y))) =
        UMST.ClassicalDPI.summary K (UMST.ConditionalInformation.withReadout (fun y => obs (t.eval (env x₀ y)))) :=
      ext (funext fun xh => by
        simp only [outputHistory, UMST.ClassicalDPI.summary, hout xh.1 x₀])
    have hz := UMST.ConditionalInformation.readout_conditional_zero K (fun y => obs (t.eval (env x₀ y)))
    rw [hJ, hz]
    exact ⟨rfl, zero_mul _⟩
  · let x₀ : Fin nF := ⟨0, pos (productJoint p q)⟩
    have hJ : outputJoint (productJoint p q) (fun x y => obs (t.eval (env x y))) =
        UMST.ClassicalDPI.summary (productJoint p q) (fun y => obs (t.eval (env x₀ y))) :=
      ext (funext fun xc => by
        simp only [outputJoint, UMST.ClassicalDPI.summary, hout xc.1 x₀])
    have hle := UMST.ClassicalDPI.mutualInformation_summary_le (productJoint p q) (fun y => obs (t.eval (env x₀ y)))
    have hnn := UMST.ConditionalInformation.mutualInformation_nonneg
      (UMST.ClassicalDPI.summary (productJoint p q) (fun y => obs (t.eval (env x₀ y))))
    have hzero := mutualInformation_product_zero p q
    have hmi : mutualInformation (outputJoint (productJoint p q) (fun x y => obs (t.eval (env x y)))) = 0 := by
      rw [hJ]; linarith
    refine ⟨hmi, ?_⟩
    have e : UMST.ClassicalMeasurementCost.measurementEnergyLowerBound T
        (outputJoint (productJoint p q) (fun x y => obs (t.eval (env x y)))) =
        UMST.ClassicalMeasurementCost.measurementEnergyLowerBound T (productJoint p q) := by
      unfold UMST.ClassicalMeasurementCost.measurementEnergyLowerBound; rw [hmi, hzero]
    rw [e]
    exact UMST.ClassicalMeasurementCost.zero_info_zero_energy T p q

/-- **own.background_feedback_extracts_no_work**: for a feedback process whose joint `J` pairs independent
Foreground inputs with the output of a Background-labelled term, the one predicate
`UMST.ProcessFamily.SecondLaw (.measureFeedback proc) (.feedback J)` reduces to `W_ext ≤ -ΔF`: the feedback gains
no work from the Foreground, since `I(J) = 0` by own.noninterference_zero_information. Regime: finite distributions,
Foreground inputs independent of Background inputs (with correlated inputs a Background output can carry
information about the Foreground through the Background inputs, and only the conditional information vanishes), and
the bath temperature that `proc` names. -/
theorem background_feedback_extracts_no_work {nF nB nO : ℕ} {Γ : List (Ty C × Own C)} {s : Ty C} {t : Tm Γ s}
    (h : Lab t .bg) (hs : Ground s) (hΓ : GroundCtx Γ) (env : Fin nF → Fin nB → Env Γ)
    (hbg : ∀ x x' y, LAgree .bg Γ (env x y) (env x' y)) (obs : s.denote → Fin nO)
    (p : ProbDist nF) (q : ProbDist nB) (proc : UMST.ProcessFamily.FeedbackProcess) :
    UMST.ProcessFamily.SecondLaw (.measureFeedback proc)
        (.feedback (outputJoint (productJoint p q) (fun x y => obs (t.eval (env x y))))) ↔
      proc.extWork ≤ -proc.deltaFreeEnergy := by
  have hmi := ((noninterference_zero_information h hs hΓ env hbg obs 0).2 p q).1
  show proc.extWork ≤ -proc.deltaFreeEnergy + kB * proc.bath.bathTemp.val *
      mutualInformation (outputJoint (productJoint p q) (fun x y => obs (t.eval (env x y)))) ↔ _
  rw [hmi, mul_zero, add_zero]

end Information

section EvidenceProduct

/-! ### The product of the evidence meet order and the dual ownership order

`EvidenceFormMeet.lean` (the evidence_form.* rows) is not a target of the lakefile, so its order is restated here:
the seven forms ranked as there, the meet the weaker form. The grade of a value is the pair (evidence, ownership);
the evidence coordinate is ordered by the meet (`meet a b = a`), the ownership coordinate by the dual of `le`, so the
meet-based `derive` takes the weaker evidence and the join of the owners: a value derived from a Foreground input is
Foreground. -/

/-- The seven evidence forms, as in `EvidenceFormMeet.lean`. -/
inductive EvidenceForm where
  | derived | bounded | measured | cited | policy | definition | absent
  deriving DecidableEq

/-- The rank of `EvidenceFormMeet.rank`. -/
def EvidenceForm.rank : EvidenceForm → Nat
  | .absent => 0
  | .definition => 1
  | .policy => 2
  | .cited => 3
  | .measured => 4
  | .bounded => 5
  | .derived => 6

/-- The evidence meet of `EvidenceFormMeet.meet`: the weaker form. -/
def EvidenceForm.meet (a b : EvidenceForm) : EvidenceForm := if a.rank ≤ b.rank then a else b

/-- The evidence join: the stronger form. -/
def EvidenceForm.join (a b : EvidenceForm) : EvidenceForm := if a.rank ≤ b.rank then b else a

variable {C : Type} [DecidableEq C]

/-- The ownership meet: `bg` absorbs, an atom met with itself is itself, two different atoms meet at `bg`, and
`conflict` is the unit. -/
def ownMeet : Own C → Own C → Own C
  | .conflict, b => b
  | .fg c, .conflict => .fg c
  | .fg c, .fg d => if c = d then .fg c else .bg
  | .fg _, .bg => .bg
  | .bg, _ => .bg

/-- The product order: weaker-or-equal evidence and more-or-equally owned. -/
def gradeLe (x y : EvidenceForm × Own C) : Prop := x.1.meet y.1 = x.1 ∧ le y.2 x.2

/-- The meet-based derive: the weaker evidence and the join of the owners. -/
def derive (x y : EvidenceForm × Own C) : EvidenceForm × Own C := (x.1.meet y.1, join x.2 y.2)

/-- The product join: the stronger evidence and the meet of the owners. -/
def gradeJoin (x y : EvidenceForm × Own C) : EvidenceForm × Own C := (x.1.join y.1, ownMeet x.2 y.2)

/-- **own.evidence_product_lattice**: the product order is a partial order in which `derive` is the greatest lower
bound and `gradeJoin` the least upper bound, so the product is a lattice; `derive` is monotone and acts by the
evidence meet on the first coordinate and the ownership join on the second. -/
theorem evidence_product_lattice :
    (∀ x : EvidenceForm × Own C, gradeLe x x) ∧
    (∀ x y z : EvidenceForm × Own C, gradeLe x y → gradeLe y z → gradeLe x z) ∧
    (∀ x y : EvidenceForm × Own C, gradeLe x y → gradeLe y x → x = y) ∧
    (∀ x y : EvidenceForm × Own C, gradeLe (derive x y) x ∧ gradeLe (derive x y) y ∧
      ∀ z, gradeLe z x → gradeLe z y → gradeLe z (derive x y)) ∧
    (∀ x y : EvidenceForm × Own C, gradeLe x (gradeJoin x y) ∧ gradeLe y (gradeJoin x y) ∧
      ∀ z, gradeLe x z → gradeLe y z → gradeLe (gradeJoin x y) z) ∧
    (∀ x x' y y' : EvidenceForm × Own C, gradeLe x x' → gradeLe y y' → gradeLe (derive x y) (derive x' y')) ∧
    (∀ x y : EvidenceForm × Own C, (derive x y).1 = x.1.meet y.1 ∧ (derive x y).2 = join x.2 y.2) := by
  have eLe : ∀ a b : EvidenceForm, a.meet b = a ↔ a.rank ≤ b.rank := by
    intro a b; cases a <;> cases b <;> decide
  have eInj : ∀ a b : EvidenceForm, a.rank = b.rank → a = b := by
    intro a b; cases a <;> cases b <;> decide
  have eMeetRank : ∀ a b : EvidenceForm, (a.meet b).rank = min a.rank b.rank := by
    intro a b; unfold EvidenceForm.meet; split_ifs <;> omega
  have eJoinRank : ∀ a b : EvidenceForm, (a.join b).rank = max a.rank b.rank := by
    intro a b; unfold EvidenceForm.join; split_ifs <;> omega
  have eTrans : ∀ a b c : EvidenceForm, a.meet b = a → b.meet c = b → a.meet c = a := fun a b c h₁ h₂ =>
    (eLe a c).2 (Nat.le_trans ((eLe a b).1 h₁) ((eLe b c).1 h₂))
  have eMeet : ∀ a b z : EvidenceForm, (a.meet b).meet a = a.meet b ∧ (a.meet b).meet b = a.meet b ∧
      (z.meet a = z → z.meet b = z → z.meet (a.meet b) = z) := fun a b z =>
    ⟨(eLe _ _).2 (by rw [eMeetRank]; omega), (eLe _ _).2 (by rw [eMeetRank]; omega), fun h₁ h₂ =>
      (eLe _ _).2 (by have := (eLe _ _).1 h₁; have := (eLe _ _).1 h₂; rw [eMeetRank]; omega)⟩
  have eJoin : ∀ a b z : EvidenceForm, a.meet (a.join b) = a ∧ b.meet (a.join b) = b ∧
      (a.meet z = a → b.meet z = b → (a.join b).meet z = a.join b) := fun a b z =>
    ⟨(eLe _ _).2 (by rw [eJoinRank]; omega), (eLe _ _).2 (by rw [eJoinRank]; omega), fun h₁ h₂ =>
      (eLe _ _).2 (by have := (eLe _ _).1 h₁; have := (eLe _ _).1 h₂; rw [eJoinRank]; omega)⟩
  have fgLe : ∀ (e : C) (a : Own C), le (Own.fg e) a → a = .fg e ∨ a = .conflict := by
    intro e a h
    cases a with
    | bg => simp [join] at h
    | fg c =>
      left
      by_cases hc : e = c
      · rw [hc]
      · simp [join, hc] at h
    | conflict => right; rfl
  have oMeetL : ∀ a b : Own C, le (ownMeet a b) a := by
    intro a b
    cases a with
    | bg => rfl
    | conflict => cases b <;> rfl
    | fg c =>
      cases b with
      | bg => rfl
      | conflict => exact join_idempotent _
      | fg d => by_cases h : c = d <;> simp [ownMeet, join, h]
  have oMeetR : ∀ a b : Own C, le (ownMeet a b) b := by
    intro a b
    cases a with
    | bg => rfl
    | conflict => exact join_idempotent _
    | fg c =>
      cases b with
      | bg => rfl
      | conflict => rfl
      | fg d => by_cases h : c = d <;> simp [ownMeet, join, h]
  have oMeetG : ∀ a b z : Own C, le z a → le z b → le z (ownMeet a b) := by
    intro a b z ha hb
    cases z with
    | bg => rfl
    | conflict =>
      have ha' : a = .conflict := ha.symm
      have hb' : b = .conflict := hb.symm
      subst ha' hb'; rfl
    | fg e =>
      rcases fgLe e a ha with rfl | rfl <;> rcases fgLe e b hb with rfl | rfl <;> simp [ownMeet, join]
  have eRefl : ∀ a : EvidenceForm, a.meet a = a := fun a => (eLe a a).2 (Nat.le_refl _)
  have eAnti : ∀ a b : EvidenceForm, a.meet b = a → b.meet a = b → a = b := fun a b h₁ h₂ =>
    eInj a b (Nat.le_antisymm ((eLe a b).1 h₁) ((eLe b a).1 h₂))
  have glb : ∀ x y : EvidenceForm × Own C, gradeLe (derive x y) x ∧ gradeLe (derive x y) y ∧
      ∀ z, gradeLe z x → gradeLe z y → gradeLe z (derive x y) := fun x y =>
    ⟨⟨(eMeet x.1 y.1 x.1).1, le_join_left _ _⟩, ⟨(eMeet x.1 y.1 x.1).2.1, le_join_right _ _⟩,
      fun z hx hy => ⟨(eMeet x.1 y.1 z.1).2.2 hx.1 hy.1, join_least hx.2 hy.2⟩⟩
  have trans' : ∀ x y z : EvidenceForm × Own C, gradeLe x y → gradeLe y z → gradeLe x z := fun x y z hxy hyz =>
    ⟨eTrans _ _ _ hxy.1 hyz.1, le_trans hyz.2 hxy.2⟩
  refine ⟨fun x => ⟨eRefl x.1, join_idempotent x.2⟩, trans', fun x y hxy hyx =>
    Prod.ext (eAnti _ _ hxy.1 hyx.1) (le_antisymm hyx.2 hxy.2), glb, fun x y =>
    ⟨⟨(eJoin x.1 y.1 x.1).1, oMeetL _ _⟩, ⟨(eJoin x.1 y.1 x.1).2.1, oMeetR _ _⟩,
      fun z hx hy => ⟨(eJoin x.1 y.1 z.1).2.2 hx.1 hy.1, oMeetG _ _ _ hx.2 hy.2⟩⟩, ?_, fun _ _ => ⟨rfl, rfl⟩⟩
  intro x x' y y' hx hy
  exact (glb x' y').2.2 _ (trans' _ _ _ (glb x y).1 hx) (trans' _ _ _ (glb x y).2.1 hy)

end EvidenceProduct

section Inference

variable {C : Type} [DecidableEq C]

/-- The join of the labels `f b` over a list of nodes. -/
def joinOver {N : Type} (f : N → Own C) : List N → Own C
  | [] => .bg
  | b :: bs => join (f b) (joinOver f bs)

/-- **own.label_inference_least**: on a dependency relation `E` whose closure from each node is the finite list
`reach a` and whose out-edges are the finite list `succ a` (every finite crate graph), with declared labels `base`,
the labelling `L a = ⨆_{b ∈ reach a} base b` (the join over the dependencies' labels) satisfies `base a ≤ L a` and
`L b ≤ L a` on every edge, is below every labelling that does, and is the fixed point
`L a = base a ⊔ ⨆_{a → b} L b`: the least fixed point (Knaster–Tarski on the finite case), which own-deps computes. -/
theorem label_inference_least {N : Type} (E : N → N → Prop) (base : N → Own C) (reach succ : N → List N)
    (hreach : ∀ a b, b ∈ reach a ↔ Relation.ReflTransGen E a b) (hsucc : ∀ a b, b ∈ succ a ↔ E a b) :
    (∀ a, le (base a) (joinOver base (reach a))) ∧
    (∀ a b, E a b → le (joinOver base (reach b)) (joinOver base (reach a))) ∧
    (∀ L : N → Own C, (∀ a, le (base a) (L a)) → (∀ a b, E a b → le (L b) (L a)) →
      ∀ a, le (joinOver base (reach a)) (L a)) ∧
    (∀ a, joinOver base (reach a) = join (base a) (joinOver (fun b => joinOver base (reach b)) (succ a))) := by
  have memLe : ∀ (f : N → Own C) (xs : List N) b, b ∈ xs → le (f b) (joinOver f xs) := by
    intro f xs b hb
    induction xs with
    | nil => cases hb
    | cons x xs ih =>
      rcases List.mem_cons.mp hb with e | e
      · subst e; exact le_join_left _ _
      · exact le_trans (ih e) (le_join_right _ _)
  have least : ∀ (f : N → Own C) (xs : List N) u, (∀ b ∈ xs, le (f b) u) → le (joinOver f xs) u := by
    intro f xs u h
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      exact join_least (h x (List.mem_cons_self ..)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))
  have p1 : ∀ a, le (base a) (joinOver base (reach a)) := fun a =>
    memLe base _ a ((hreach a a).2 Relation.ReflTransGen.refl)
  have p2 : ∀ a b, E a b → le (joinOver base (reach b)) (joinOver base (reach a)) := fun a b e =>
    least base _ _ fun x hx => memLe base _ x ((hreach a x).2 (Relation.ReflTransGen.head e ((hreach b x).1 hx)))
  refine ⟨p1, p2, fun L hb hE a => least base _ _ fun x hx =>
    le_trans (hb x) (dep_monotone E L hE ((hreach a x).1 hx)), fun a => le_antisymm ?_ ?_⟩
  · refine least base _ _ fun x hx => ?_
    rcases Relation.ReflTransGen.cases_head ((hreach a x).1 hx) with e | ⟨c, hac, hcx⟩
    · subst e; exact le_join_left _ _
    · exact le_trans (memLe base _ x ((hreach c x).2 hcx))
        (le_trans (memLe (fun b => joinOver base (reach b)) _ c ((hsucc a c).2 hac)) (le_join_right _ _))
  · exact join_least (p1 a) (least _ _ _ fun c hc => p2 a c ((hsucc a c).1 hc))

end Inference

end UMST.OwnershipFlow
