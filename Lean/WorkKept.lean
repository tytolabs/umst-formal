-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
/-
  UMST-Formal: WorkKept.lean

  The laws the family sort of failed attempts relies on. An attempt carries the obligations it covers, its evidence
  grade (one of the seven forms of `EvidenceFormMeet`) and the landed work it kept (a grow-only state of
  `GSetFold`). Attempt `a` dominates attempt `b` when `a` covers `b`'s obligations, `a`'s grade is at least `b`'s
  in the meet order (`meet b a = b`) and `a`'s landed work contains `b`'s.

  1. `dominance_partial_order`: dominance is reflexive, transitive and antisymmetric; the grade part composes
     `meet_idempotent`, `meet_associative` and `meet_commutative`.
  2. `family_join_semilattice`: the family join (union of obligations, the stronger grade by
     `OwnershipFlow.evidenceJoin`, union of landed work) is the least upper bound in dominance, so attempts form a
     join semilattice; the join is monotone, and the landed work of a join of two ledger folds is the fold of the ledgers laid end to end (`GSetFold.fold_append_join`).
  3. `route_barrier_invariant`: every route (fold rows, cite landed work, resume) keeps the work it starts with,
     and so does every composite of routes; the barrier h = |work kept| - |work at the start| stays non-negative
     and never falls.
  4. `route_account_one_inequality`: the account of a route step, ΔF = work newly kept, W_in = work done,
     dissipation = work redone, satisfies ΔF + D = W_in with D ≥ 0, and accounts add under composition; a route's
     account is the cardinality identity |s ∪ t| + |s ∩ t| = |s| + |t|, and its step is a step of the one
     inequality ΔF ≤ W_in + k_B·T·I with I = 0 (`OneInequalitySecondLaw.oneInequality`, the form the transition
     case of `SecondLaw` takes), so composite routes satisfy it by `oneInequality_chain`.
  5. `hodge_gradient_consistent`: a comparison flow on attempts that is curl-free on every triangle is skew and
     equals the gradient of its potential from any base attempt, so the HodgeRank gradient part is the whole flow;
     when the flow is non-negative (positive) along dominance (strict dominance), the potential orders attempts
     consistently with dominance. The flow of work kept is such a flow.

  Zero `axiom`, zero `sorry`.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import EvidenceFormMeet
import GSetFold
import OneInequalitySecondLaw
import OwnershipFlow

namespace UMST.WorkKept

open UMST.EvidenceFormMeet
open UMST.OwnershipFlow (evidenceJoin)

/-! ## The grade order of the evidence meet -/

/-- Grade `b` lies below grade `a` when their meet is `b`. -/
def gradeLe (b a : EvidenceForm) : Prop := meet b a = b

/-! ## Attempts and dominance -/

/-- An attempt: the obligations it covers, its evidence grade and the landed work it kept. -/
structure Attempt where
  obligations : Finset ℕ
  grade : EvidenceForm
  landed : GSetFold.State

/-- `a` dominates `b`: it covers `b`'s obligations, its grade is at least `b`'s and its landed work contains `b`'s. -/
def Dominates (a b : Attempt) : Prop :=
  b.obligations ⊆ a.obligations ∧ gradeLe b.grade a.grade ∧ b.landed ⊆ a.landed

/-- **Law 1**: dominance is a partial order. The grade part composes `meet_idempotent`, `meet_associative` and
    `meet_commutative`. -/
theorem dominance_partial_order :
    (∀ a, Dominates a a) ∧
      (∀ a b c, Dominates a b → Dominates b c → Dominates a c) ∧
      (∀ a b, Dominates a b → Dominates b a → a = b) := by
  refine ⟨fun a => ⟨subset_rfl, meet_idempotent _, subset_rfl⟩, ?_, ?_⟩
  · rintro a b c ⟨o₁, g₁, l₁⟩ ⟨o₂, g₂, l₂⟩
    refine ⟨o₂.trans o₁, ?_, l₂.trans l₁⟩
    unfold gradeLe at *
    calc meet c.grade a.grade = meet (meet c.grade b.grade) a.grade := by rw [g₂]
      _ = meet c.grade (meet b.grade a.grade) := meet_associative _ _ _
      _ = meet c.grade b.grade := by rw [g₁]
      _ = c.grade := g₂
  · rintro ⟨oa, ga, la⟩ ⟨ob, gb, lb⟩ ⟨o₁, g₁, l₁⟩ ⟨o₂, g₂, l₂⟩
    simp only [Attempt.mk.injEq]
    unfold gradeLe at *
    refine ⟨Finset.Subset.antisymm o₂ o₁, ?_, Finset.Subset.antisymm l₂ l₁⟩
    calc ga = meet ga gb := g₂.symm
      _ = meet gb ga := meet_commutative ga gb
      _ = gb := g₁

/-- The family join: union of obligations, the stronger grade, union of landed work. -/
def join (a b : Attempt) : Attempt :=
  ⟨a.obligations ∪ b.obligations, evidenceJoin a.grade b.grade, a.landed ∪ b.landed⟩

/-- **Law 2**: the family join is the least upper bound in dominance (a join semilattice), it is monotone, and the
    landed work of the join of two ledger folds is the fold of the ledgers laid end to end. -/
theorem family_join_semilattice :
    (∀ a b, Dominates (join a b) a ∧ Dominates (join a b) b) ∧
      (∀ a b c, Dominates c a → Dominates c b → Dominates c (join a b)) ∧
      (∀ a a' b, Dominates a' a → Dominates (join a' b) (join a b)) ∧
      (∀ (a b : Attempt) (xs ys : List GSetFold.Row), a.landed = GSetFold.fold xs → b.landed = GSetFold.fold ys →
        (join a b).landed = GSetFold.fold (xs ++ ys)) := by
  -- the join of two grades is the stronger form, `OwnershipFlow.evidenceJoin`
  have gub : ∀ a b : EvidenceForm, gradeLe a (evidenceJoin a b) ∧ gradeLe b (evidenceJoin a b) := by
    intro a b; unfold gradeLe; cases a <;> cases b <;> decide
  have glub : ∀ {a b c : EvidenceForm}, gradeLe a c → gradeLe b c → gradeLe (evidenceJoin a b) c := by
    intro a b c ha hb; unfold evidenceJoin; split <;> assumption
  have jub : ∀ a b : Attempt, Dominates (join a b) a ∧ Dominates (join a b) b := fun a b =>
    ⟨⟨Finset.subset_union_left, (gub _ _).1, Finset.subset_union_left⟩,
      ⟨Finset.subset_union_right, (gub _ _).2, Finset.subset_union_right⟩⟩
  have jlub : ∀ {a b c : Attempt}, Dominates c a → Dominates c b → Dominates c (join a b) := fun ha hb =>
    ⟨Finset.union_subset ha.1 hb.1, glub ha.2.1 hb.2.1, Finset.union_subset ha.2.2 hb.2.2⟩
  refine ⟨jub, fun _ _ _ => jlub, fun a a' b h => ?_, fun a b xs ys ha hb => ?_⟩
  · have := dominance_partial_order.2.1
    exact jlub (this _ _ _ (jub a' b).1 h) (jub a' b).2
  · show a.landed ∪ b.landed = _
    rw [ha, hb, (GSetFold.fold_append_join xs ys).1]

/-! ## Routes and the work-kept barrier -/

/-- The three routes of the family sort: fold ledger rows into the representative, cite another attempt's landed
    work, resume from kept work. Each adds work to the state and removes none. -/
inductive Route where
  | fold (rows : List GSetFold.Row)
  | cite (work : GSetFold.State)
  | resume (work : GSetFold.State)

/-- The work a route brings. -/
def Route.added : Route → GSetFold.State
  | .fold rows => GSetFold.fold rows
  | .cite work => work
  | .resume work => work

/-- Applying a route to the work kept. -/
def Route.apply (r : Route) (s : GSetFold.State) : GSetFold.State := s ∪ r.added

/-- The composite of a list of routes, applied in order. -/
def applyAll (rs : List Route) (s : GSetFold.State) : GSetFold.State := rs.foldl (fun s r => r.apply s) s

/-- The work-kept barrier: work kept minus work at the start. -/
def barrier (start s : GSetFold.State) : ℤ := (s.card : ℤ) - start.card

/-- **Law 3**: every route and every composite of routes keeps the work it starts with; the safe set
    `start ⊆ s` is forward invariant, on it the barrier is non-negative, and the barrier never falls. -/
theorem route_barrier_invariant :
    (∀ (r : Route) s, s ⊆ r.apply s) ∧
      (∀ rs s, s ⊆ applyAll rs s) ∧
      (∀ start rs s, start ⊆ s → start ⊆ applyAll rs s ∧ 0 ≤ barrier start (applyAll rs s)) ∧
      (∀ start rs s, barrier start s ≤ barrier start (applyAll rs s)) := by
  have applyAll_inflationary : ∀ (rs : List Route) (s : GSetFold.State), s ⊆ applyAll rs s := by
    intro rs
    induction rs with
    | nil => intro s; exact subset_rfl
    | cons r rs ih => intro s; exact (Finset.subset_union_left).trans (ih (r.apply s))
  refine ⟨fun r s => Finset.subset_union_left, applyAll_inflationary, fun start rs s h => ?_, fun start rs s => ?_⟩
  · have h' := h.trans (applyAll_inflationary rs s)
    refine ⟨h', ?_⟩
    unfold barrier
    have := Finset.card_le_card h'
    omega
  · unfold barrier
    have := Finset.card_le_card (applyAll_inflationary rs s)
    omega

/-! ## The account of a route step -/

/-- A step's account: work newly kept and work redone; work done is their sum. -/
structure Account where
  newlyKept : ℕ
  redone : ℕ

def Account.workIn (a : Account) : ℕ := a.newlyKept + a.redone

def Account.deltaF (a : Account) : ℕ := a.newlyKept

def Account.dissipation (a : Account) : ℕ := a.redone

/-- Sequential composition of accounts. -/
def Account.chain (a b : Account) : Account := ⟨a.newlyKept + b.newlyKept, a.redone + b.redone⟩

/-- The account of a route on the work kept: the work it brings that was not kept, and the work it brings that was. -/
def Route.account (r : Route) (s : GSetFold.State) : Account := ⟨(r.added \ s).card, (s ∩ r.added).card⟩

/-- **Law 4**: ΔF + D = W_in with D ≥ 0, so ΔF ≤ W_in; accounts add under composition; the work kept never falls
    below the start; a route's account is its cardinality identity (ΔF is the growth of the work kept and W_in the
    work it brings). -/
theorem route_account_one_inequality :
    (∀ a : Account, a.deltaF + a.dissipation = a.workIn ∧ a.deltaF ≤ a.workIn) ∧
      (∀ a b : Account, (a.chain b).workIn = a.workIn + b.workIn ∧ (a.chain b).deltaF = a.deltaF + b.deltaF ∧
        (a.chain b).dissipation = a.dissipation + b.dissipation) ∧
      (∀ start kept : ℕ, ∀ as : List Account, start ≤ kept → start ≤ as.foldl (fun k a => k + a.deltaF) kept) ∧
      (∀ (r : Route) s, (r.apply s).card = s.card + (r.account s).deltaF ∧ (r.account s).workIn = r.added.card) := by
  refine ⟨fun a => ⟨rfl, Nat.le_add_right _ _⟩, fun a b => ⟨by simp only [Account.workIn, Account.chain]; omega,
    rfl, rfl⟩, fun start kept as h => ?_, fun r s => ⟨?_, ?_⟩⟩
  · induction as generalizing kept with
    | nil => exact h
    | cons a as ih => exact ih _ (h.trans (Nat.le_add_right _ _))
  · simp only [Route.apply, Route.account, Account.deltaF]
    rw [Finset.union_comm, ← Finset.card_sdiff_add_card r.added s]
    omega
  · simp only [Route.account, Account.workIn]
    rw [Finset.inter_comm]
    exact Finset.card_sdiff_add_card_inter r.added s

open UMST.OneInequalitySecondLaw UMST.LandauerLaw in
/-- A route's step of the one inequality at a bath: ΔF the growth of the work kept, W_in the work brought, I = 0. -/
noncomputable def Route.step (bath : HeatBath) (r : Route) (s : GSetFold.State) : Step where
  bath := bath
  deltaF := ((r.apply s).card : ℝ) - s.card
  wIn := r.added.card
  infoI := 0

open UMST.OneInequalitySecondLaw UMST.LandauerLaw in
/-- A route's step satisfies the one inequality ΔF ≤ W_in + k_B·T·I at I = 0, with slack the work redone, and two
    route steps at one bath chain by `oneInequality_chain`. -/
theorem route_step_oneInequality (bath : HeatBath) :
    (∀ (r : Route) s, oneInequality (r.step bath s) ∧
        (r.step bath s).wIn - (r.step bath s).deltaF = ((r.account s).dissipation : ℝ)) ∧
      (∀ (r₁ r₂ : Route) s₁ s₂, oneInequality (Step.chain (r₁.step bath s₁) (r₂.step bath s₂) rfl)) := by
  have one : ∀ (r : Route) s, oneInequality (r.step bath s) ∧
      (r.step bath s).wIn - (r.step bath s).deltaF = ((r.account s).dissipation : ℝ) := by
    intro r s
    obtain ⟨hk, hw⟩ := route_account_one_inequality.2.2.2 r s
    simp only [Account.workIn, Account.deltaF, Account.dissipation] at hk hw ⊢
    simp only [oneInequality, Route.step, mul_zero, add_zero]
    have hk' : ((r.apply s).card : ℝ) = s.card + (r.account s).newlyKept := by exact_mod_cast hk
    have hw' : ((r.added).card : ℝ) = (r.account s).newlyKept + (r.account s).redone := by exact_mod_cast hw.symm
    rw [hk', hw']
    constructor
    · have : (0 : ℝ) ≤ (r.account s).redone := Nat.cast_nonneg _
      linarith
    · ring
  exact ⟨one, fun r₁ r₂ s₁ s₂ => oneInequality_chain (r₁.step bath s₁) (r₂.step bath s₂) rfl (one r₁ s₁).1 (one r₂ s₂).1⟩

/-! ## HodgeRank on a curl-free family -/

/-- **Law 5**: a comparison flow curl-free on every triangle is skew, equals the gradient of its potential from any
    base attempt (so its curl and harmonic parts vanish and the gradient part is the whole flow), and its potential
    orders attempts consistently with dominance (strictly along strict dominance). -/
theorem hodge_gradient_consistent (Y : Attempt → Attempt → ℤ) (o : Attempt)
    (curl : ∀ i j k, Y i j + Y j k = Y i k) :
    (∀ i, Y i i = 0) ∧ (∀ i j, Y i j + Y j i = 0) ∧ (∀ i j, Y i j = Y o j - Y o i) ∧
      ((∀ a b, Dominates b a → 0 ≤ Y a b) → ∀ a b, Dominates b a → Y o a ≤ Y o b) ∧
      ((∀ a b, Dominates b a → ¬ Dominates a b → 0 < Y a b) →
        ∀ a b, Dominates b a → ¬ Dominates a b → Y o a < Y o b) := by
  have h0 : ∀ i, Y i i = 0 := fun i => by have := curl i i i; omega
  refine ⟨h0, fun i j => by have := curl i j i; have := h0 i; omega, fun i j => by have := curl o i j; omega,
    fun hm a b hd => by have := curl o a b; have := hm a b hd; omega,
    fun hs a b hd hn => by have := curl o a b; have := hs a b hd hn; omega⟩

/-- The flow of work kept, `Y a b = |landed b| - |landed a|`, is curl-free and non-negative along dominance, so
    Law 5 ranks attempts by it consistently with dominance. -/
theorem workFlow_curl_free_and_monotone :
    (∀ i j k : Attempt, (((j.landed.card : ℤ) - i.landed.card) + ((k.landed.card : ℤ) - j.landed.card)) =
        (k.landed.card : ℤ) - i.landed.card) ∧
      (∀ a b : Attempt, Dominates b a → 0 ≤ (b.landed.card : ℤ) - a.landed.card) := by
  refine ⟨fun i j k => by ring, fun a b h => ?_⟩
  have := Finset.card_le_card h.2.2
  omega

end UMST.WorkKept
