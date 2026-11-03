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

  Composed, not re-proved: `Own` with `conflict` as the revoked trust is an instance of the trust algebra
  `Crypto.Composability.Spec`, and `own_trust_algebra` reads `Crypto.Composability.TrustAlgebra` at it.

  Zero `axiom`, zero `sorry`. The order is a Definition on labels; the SecondLaw predicate does not enter it.
-/
import Mathlib.Logic.Relation
import Crypto.Composability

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

/-- The semilattice order: `a ≤ b` when `a ⊔ b = b`. -/
def le (a b : Own C) : Prop := join a b = b

instance (a b : Own C) : Decidable (le a b) := inferInstanceAs (Decidable (join a b = b))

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

theorem le_refl (a : Own C) : le a a := join_idempotent a

theorem le_trans {a b c : Own C} (hab : le a b) (hbc : le b c) : le a c := by
  unfold le at *
  calc join a c = join a (join b c) := by rw [hbc]
    _ = join (join a b) c := (join_associative a b c).symm
    _ = c := by rw [hab, hbc]

theorem le_antisymm {a b : Own C} (hab : le a b) (hba : le b a) : a = b := by
  unfold le at *
  rw [← hab, join_commutative, hba]

theorem le_join_left (a b : Own C) : le a (join a b) := by
  unfold le; rw [← join_associative, join_idempotent]

theorem le_join_right (a b : Own C) : le b (join a b) := by
  rw [join_commutative a b]; exact le_join_left b a

theorem join_least {a b c : Own C} (hac : le a c) (hbc : le b c) : le (join a b) c := by
  unfold le at *
  rw [join_associative, hbc, hac]

/-- **own.join_monotone**: the join is monotone in both arguments. -/
theorem join_monotone {a a' b b' : Own C} (ha : le a a') (hb : le b b') : le (join a b) (join a' b') :=
  join_least (le_trans ha (le_join_left a' b')) (le_trans hb (le_join_right a' b'))

/-- The stated order: `bg ≤ fg c ≤ conflict`, and `conflict` lies below no atom. -/
theorem bg_le (a : Own C) : le .bg a := rfl

theorem fg_le_conflict (c : C) : le (.fg c) (.conflict : Own C) := rfl

theorem conflict_not_le_fg (c : C) : ¬ le (.conflict : Own C) (.fg c) := by
  simp [le, join]

theorem fg_le_fg_iff {c d : C} : le (.fg c : Own C) (.fg d) ↔ c = d := by
  by_cases h : c = d
  · subst h; simp [le, join]
  · simp [le, join, h]

theorem le_bg_iff {a : Own C} : le a .bg ↔ a = .bg := by
  cases a <;> simp [le, join]

theorem join_conflict_right (a : Own C) : join a .conflict = .conflict := by
  cases a <;> rfl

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
  revoke_absorb_left := fun _ T => join_conflict_right T

/-- The trust-algebra laws of `Crypto.Composability.TrustAlgebra`, read at the ownership grade. -/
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
  | refl => exact le_refl _
  | tail _ hbc ih => exact le_trans (hE _ _ hbc) ih

/-- Corollary: no atom of another owner lies in the closure of an owner's node. -/
theorem dep_no_cross_owner (E : N → N → Prop) (own : N → Own C)
    (hE : ∀ a b, E a b → le (own b) (own a)) {a b : N} {c d : C}
    (ha : own a = .fg c) (hb : own b = .fg d) (hcd : d ≠ c) (h : Relation.ReflTransGen E a b) : False := by
  have hle := dep_monotone E own hE h
  rw [ha, hb] at hle
  exact hcd (fg_le_fg_iff.mp hle)

/-- Corollary: a Background node reaches Background nodes only. -/
theorem dep_bg_closure (E : N → N → Prop) (own : N → Own C)
    (hE : ∀ a b, E a b → le (own b) (own a)) {a b : N}
    (ha : own a = .bg) (h : Relation.ReflTransGen E a b) : own b = .bg := by
  have hle := dep_monotone E own hE h
  rw [ha] at hle
  exact le_bg_iff.mp hle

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

theorem witness_edges_monotone : ∀ a b, WitnessEdge a b → le (witnessOwn b) (witnessOwn a) := by
  intro a b h
  cases h <;> rfl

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

/-- Agreement of two environments on every variable whose label is at most `l`. -/
def Agree (Γ : Nat → Own C) (l : Own C) (ρ₁ ρ₂ : Nat → Val) : Prop :=
  ∀ x, le (Γ x) l → ρ₁ x = ρ₂ x

theorem Agree.mono {Γ : Nat → Own C} {l l' : Own C} {ρ₁ ρ₂ : Nat → Val} (h : Agree Γ l' ρ₁ ρ₂) (hl : le l l') :
    Agree Γ l ρ₁ ρ₂ :=
  fun x hx => h x (le_trans hx hl)

/-- **own.noninterference**: a term typed at `l` evaluates to equal results under two environments that agree on
every variable whose label is at most `l`. Proved by induction on the typing derivation. -/
theorem noninterference {Γ : Nat → Own C} {t : Term} {l : Own C} (h : HasLabel Γ t l) :
    ∀ ρ₁ ρ₂, Agree Γ l ρ₁ ρ₂ → eval ρ₁ t = eval ρ₂ t := by
  induction h with
  | var => intro ρ₁ ρ₂ hag; simp only [eval]; rw [hag _ (le_refl _)]
  | lit => intro _ _ _; rfl
  | add _ _ iha ihb =>
    intro ρ₁ ρ₂ hag; simp only [eval]
    rw [iha ρ₁ ρ₂ (hag.mono (le_join_left _ _)), ihb ρ₁ ρ₂ (hag.mono (le_join_right _ _))]
  | pair _ _ iha ihb =>
    intro ρ₁ ρ₂ hag; simp only [eval]
    rw [iha ρ₁ ρ₂ (hag.mono (le_join_left _ _)), ihb ρ₁ ρ₂ (hag.mono (le_join_right _ _))]
  | fst _ iha => intro ρ₁ ρ₂ hag; simp only [eval]; rw [iha ρ₁ ρ₂ hag]
  | snd _ iha => intro ρ₁ ρ₂ hag; simp only [eval]; rw [iha ρ₁ ρ₂ hag]
  | ifz _ _ _ ihc iha ihb =>
    intro ρ₁ ρ₂ hag; simp only [eval]
    rw [ihc ρ₁ ρ₂ (hag.mono (le_join_left _ _)),
      iha ρ₁ ρ₂ (hag.mono (le_trans (le_join_left _ _) (le_join_right _ _))),
      ihb ρ₁ ρ₂ (hag.mono (le_trans (le_join_right _ _) (le_join_right _ _)))]
  | @letIn Γ a b l₁ l₂ _ _ iha ihb =>
    intro ρ₁ ρ₂ hag
    simp only [eval]
    rw [iha ρ₁ ρ₂ (hag.mono (le_join_left _ _))]
    cases eval ρ₂ a with
    | none => rfl
    | some v =>
      apply ihb
      intro x hx
      cases x with
      | zero => rfl
      | succ n => exact hag n (le_trans hx (le_join_right _ _))
  | sub _ hll' ih => intro ρ₁ ρ₂ hag; exact ih ρ₁ ρ₂ (hag.mono hll')

/-- The headline case `l = bg`: a Background term depends on Background variables only. -/
theorem noninterference_bg {Γ : Nat → Own C} {t : Term} (h : HasLabel Γ t .bg) (ρ₁ ρ₂ : Nat → Val)
    (hag : ∀ x, Γ x = .bg → ρ₁ x = ρ₂ x) : eval ρ₁ t = eval ρ₂ t :=
  noninterference h ρ₁ ρ₂ (fun x hx => hag x (le_bg_iff.mp hx))

end Calculus

section Lambda

/-! ### The labelled lambda calculus

Shapes carry labels: a function shape `arr s₁ ℓa s₂ ℓr` names the label `ℓa` its argument may carry and the latent
label `ℓr` of its result. Terms are intrinsically shaped over a context of labelled entries, and evaluation is a
total denotational semantics. The labelling judgment `Lab` gives `lam` the label `bg` (building a closure reads
nothing) and an application the join of the latent label and the function's own label. -/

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

variable [DecidableEq C]

/-- The labelling judgment of the lambda calculus. -/
inductive Lab : {Γ : List (Ty C × Own C)} → {s : Ty C} → Tm Γ s → Own C → Prop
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
  | sub {Γ s} {t : Tm Γ s} {l l'} : Lab t l → le l l' → Lab t l'

/-- The logical relation at observer `o`: equal naturals, related components, and functions that map related
arguments (at the argument label) to related results (at the latent label). -/
def VRel (o : Own C) : (s : Ty C) → s.denote → s.denote → Prop
  | .nat, a, b => a = b
  | .prod s₁ s₂, a, b => VRel o s₁ a.1 b.1 ∧ VRel o s₂ a.2 b.2
  | .arr s₁ ℓa s₂ ℓr, f, g => ∀ v w, (le ℓa o → VRel o s₁ v w) → le ℓr o → VRel o s₂ (f v) (g w)

/-- Values related at a label: related when the label is visible to the observer. -/
def Rel (o : Own C) (s : Ty C) (ℓ : Own C) (v w : s.denote) : Prop := le ℓ o → VRel o s v w

def EnvRel (o : Own C) : (Γ : List (Ty C × Own C)) → Env Γ → Env Γ → Prop
  | [], _, _ => True
  | e :: Γ, ρ, ρ' => Rel o e.1 e.2 ρ.1 ρ'.1 ∧ EnvRel o Γ ρ.2 ρ'.2

theorem Var.lookup_rel (o : Own C) : {Γ : List (Ty C × Own C)} → {e : Ty C × Own C} → (x : Var Γ e) →
    {ρ₁ ρ₂ : Env Γ} → EnvRel o Γ ρ₁ ρ₂ → Rel o e.1 e.2 (x.lookup ρ₁) (x.lookup ρ₂)
  | _, _, .here, _, _, h => h.1
  | _, _, .there x, _, _, h => x.lookup_rel o h.2

/-- The fundamental lemma of the logical relation, by induction on the labelling derivation. -/
theorem Lab.fundamental (o : Own C) {Γ : List (Ty C × Own C)} {s : Ty C} {t : Tm Γ s} {l : Own C}
    (h : Lab t l) : ∀ ρ₁ ρ₂, EnvRel o Γ ρ₁ ρ₂ → Rel o s l (t.eval ρ₁) (t.eval ρ₂) := by
  induction h with
  | var x => intro ρ₁ ρ₂ hρ; exact x.lookup_rel o hρ
  | lit => intro _ _ _ _; rfl
  | add _ _ iha ihb =>
    intro ρ₁ ρ₂ hρ hl
    have ha := iha ρ₁ ρ₂ hρ (le_trans (le_join_left _ _) hl)
    have hb := ihb ρ₁ ρ₂ hρ (le_trans (le_join_right _ _) hl)
    show (_ : Nat) + _ = _ + _
    exact congrArg₂ (· + ·) ha hb
  | pair _ _ iha ihb =>
    intro ρ₁ ρ₂ hρ hl
    exact ⟨iha ρ₁ ρ₂ hρ (le_trans (le_join_left _ _) hl), ihb ρ₁ ρ₂ hρ (le_trans (le_join_right _ _) hl)⟩
  | fst _ iha => intro ρ₁ ρ₂ hρ hl; exact (iha ρ₁ ρ₂ hρ hl).1
  | snd _ iha => intro ρ₁ ρ₂ hρ hl; exact (iha ρ₁ ρ₂ hρ hl).2
  | @ifz Γ s c a b l₀ l₁ l₂ _ _ _ ihc iha ihb =>
    intro ρ₁ ρ₂ hρ hl
    have hc : c.eval ρ₁ = c.eval ρ₂ := ihc ρ₁ ρ₂ hρ (le_trans (le_join_left _ _) hl)
    show VRel o s (ifzN (c.eval ρ₁) (a.eval ρ₁) (b.eval ρ₁)) (ifzN (c.eval ρ₂) (a.eval ρ₂) (b.eval ρ₂))
    rw [hc]
    cases (c.eval ρ₂ : Nat) with
    | zero => exact iha ρ₁ ρ₂ hρ (le_trans (le_trans (le_join_left l₁ l₂) (le_join_right l₀ _)) hl)
    | succ _ => exact ihb ρ₁ ρ₂ hρ (le_trans (le_trans (le_join_right l₁ l₂) (le_join_right l₀ _)) hl)
  | lam _ ihb =>
    intro ρ₁ ρ₂ hρ _ v w hvw hr
    exact ihb (v, ρ₁) (w, ρ₂) ⟨hvw, hρ⟩ hr
  | app _ _ hlx ihf ihx =>
    intro ρ₁ ρ₂ hρ hl
    exact ihf ρ₁ ρ₂ hρ (le_trans (le_join_right _ _) hl) _ _
      (fun ha => ihx ρ₁ ρ₂ hρ (le_trans hlx ha)) (le_trans (le_join_left _ _) hl)
  | sub _ hll' ih => intro ρ₁ ρ₂ hρ hl; exact ih ρ₁ ρ₂ hρ (le_trans hll' hl)

/-- Ground shapes: naturals and products of ground shapes. -/
inductive Ground : Ty C → Prop
  | nat : Ground .nat
  | prod {a b : Ty C} : Ground a → Ground b → Ground (.prod a b)

theorem Ground.vrel_iff (o : Own C) {s : Ty C} (g : Ground s) : ∀ v w : s.denote, VRel o s v w ↔ v = w := by
  induction g with
  | nat => intro v w; exact Iff.rfl
  | prod _ _ iha ihb =>
    intro v w
    show VRel o _ v.1 w.1 ∧ VRel o _ v.2 w.2 ↔ v = w
    rw [iha, ihb]
    exact ⟨fun ⟨h₁, h₂⟩ => Prod.ext h₁ h₂, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

def GroundCtx : List (Ty C × Own C) → Prop
  | [] => True
  | e :: Γ => Ground e.1 ∧ GroundCtx Γ

/-- Agreement on every variable whose label is at most `l`. -/
def LAgree (l : Own C) : (Γ : List (Ty C × Own C)) → Env Γ → Env Γ → Prop
  | [], _, _ => True
  | e :: Γ, ρ, ρ' => (le e.2 l → ρ.1 = ρ'.1) ∧ LAgree l Γ ρ.2 ρ'.2

theorem envRel_of_agree (l : Own C) : {Γ : List (Ty C × Own C)} → GroundCtx Γ → {ρ₁ ρ₂ : Env Γ} →
    LAgree l Γ ρ₁ ρ₂ → EnvRel l Γ ρ₁ ρ₂
  | [], _, _, _, _ => trivial
  | _ :: _, ⟨hg, hΓ⟩, _, _, ⟨h, hrest⟩ =>
    ⟨fun hl => ((hg.vrel_iff l _ _).mpr (h hl)), envRel_of_agree l hΓ hrest⟩

/-- **own.noninterference**: in the labelled lambda calculus, a term of ground shape labelled `l`, over a context of
ground entries, evaluates to equal results under two environments that agree on every variable whose label is at
most `l`. Functions occur inside the term; the proof is the fundamental lemma of the logical relation. -/
theorem noninterference_lambda {Γ : List (Ty C × Own C)} {s : Ty C} {t : Tm Γ s} {l : Own C} (h : Lab t l)
    (hs : Ground s) (hΓ : GroundCtx Γ) (ρ₁ ρ₂ : Env Γ) (hag : LAgree l Γ ρ₁ ρ₂) : t.eval ρ₁ = t.eval ρ₂ :=
  (hs.vrel_iff l _ _).mp (h.fundamental l ρ₁ ρ₂ (envRel_of_agree l hΓ hag) (le_refl l))

/-- The case `l = bg`: a Background term of ground shape depends on Background variables only. -/
theorem noninterference_lambda_bg {Γ : List (Ty C × Own C)} {s : Ty C} {t : Tm Γ s} (h : Lab t .bg)
    (hs : Ground s) (hΓ : GroundCtx Γ) (ρ₁ ρ₂ : Env Γ) (hag : LAgree .bg Γ ρ₁ ρ₂) : t.eval ρ₁ = t.eval ρ₂ :=
  noninterference_lambda h hs hΓ ρ₁ ρ₂ hag

/-- A witness that the relation, and not the free variables, carries the result: `fst (3, λy. h)` reads the
Foreground variable `h` inside an unapplied closure, and is labelled Background. -/
theorem witness_unapplied_closure_bg (c : C) :
    Lab (Tm.fst (Tm.pair (Tm.lit 3)
      (Tm.lam (s₁ := .nat) (ℓa := .bg) (ℓr := .fg c) (Tm.var (Var.there Var.here)))) :
        Tm [((.nat : Ty C), Own.fg c)] .nat) .bg :=
  Lab.sub (Lab.fst (Lab.sub (Lab.pair Lab.lit (Lab.lam (Lab.var _))) (le_refl _))) (le_refl _)

end Lambda

end UMST.OwnershipFlow
