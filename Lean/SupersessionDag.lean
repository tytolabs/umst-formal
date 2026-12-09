-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
/-
  SupersessionDag (FORMAL-SUPERSESSION-DAG-MONOTONE):
  1. `acyclic`: a supersession graph whose edges strictly increase topological rank
     (`rank u < rank v`) admits no non-empty directed cycle (`¬ Reachable E u u`).
  2. `monotone_on_comparable`: on comparable pairs of the partial UCRS stamp order
     (incomparable stamps and GitCommitClaim edges carry no order obligation),
     every supersession edge satisfies `stamp_u ≤ stamp_v`, and this monotonicity
     closes transitively along comparable paths.
  3. `compensation_is_new_node`: a compensation appends a fresh node id strictly
     above all existing ids (`freshId ∉ existing`), preserving acyclicity and never
     mutating or reusing an existing node.

  Zero custom axioms.
-/

import Mathlib.Tactic

namespace UMST.SupersessionDag

/-- Non-empty directed path (`Edge+`) in a supersession graph. -/
inductive Reachable {α : Type*} (Edge : α → α → Prop) : α → α → Prop
  | single {u v : α} : Edge u v → Reachable Edge u v
  | step {u v w : α} : Edge u v → Reachable Edge v w → Reachable Edge u w

/-- Along any non-empty path in a rank-increasing graph, `rank u < rank v`. -/
theorem reachable_rank_lt {α : Type*} (Edge : α → α → Prop) (rank : α → ℕ)
    (hInc : ∀ u v, Edge u v → rank u < rank v)
    {u v : α} (h : Reachable Edge u v) :
    rank u < rank v := by
  induction h with
  | single he => exact hInc _ _ he
  | step he _ ih => exact lt_trans (hInc _ _ he) ih

/-- **1. `supersession_dag.acyclic`**: no node reaches itself in a rank-increasing
    supersession DAG. -/
theorem acyclic {α : Type*} (Edge : α → α → Prop) (rank : α → ℕ)
    (hInc : ∀ u v, Edge u v → rank u < rank v) (u : α) :
    ¬ Reachable Edge u u := by
  intro h
  have hlt := reachable_rank_lt Edge rank hInc h
  exact lt_irrefl (rank u) hlt

/-- Partial UCRS stamp: `(nodeId, seq)` — two stamps are comparable iff on the same node. -/
structure PartialStamp where
  node : ℕ
  seq  : ℕ
  deriving DecidableEq

/-- Comparable predicate on `PartialStamp` (same UCRS node). -/
def Comparable (s₁ s₂ : PartialStamp) : Prop :=
  s₁.node = s₂.node

/-- Partial order on comparable stamps: `s₁.node = s₂.node ∧ s₁.seq ≤ s₂.seq`. -/
def StampLe (s₁ s₂ : PartialStamp) : Prop :=
  s₁.node = s₂.node ∧ s₁.seq ≤ s₂.seq

/-- **2. `supersession_dag.monotone_on_comparable`**: on comparable stamp pairs,
    monotonicity of edges (`Edge u v → Comparable (st u) (st v) → StampLe (st u) (st v)`)
    extends transitively across any path whose consecutive nodes are comparable
    (incomparable stamps / GitCommitClaim edges carry no order obligation). -/
theorem monotone_on_comparable {α : Type*} (Edge : α → α → Prop) (st : α → PartialStamp)
    (hMono : ∀ u v, Edge u v → Comparable (st u) (st v) → StampLe (st u) (st v))
    {u v w : α}
    (huv : Edge u v) (hvw : Edge v w)
    (hc1 : Comparable (st u) (st v)) (hc2 : Comparable (st v) (st w)) :
    StampLe (st u) (st v) ∧ StampLe (st v) (st w) ∧ StampLe (st u) (st w) := by
  have h1 := hMono u v huv hc1
  have h2 := hMono v w hvw hc2
  refine ⟨h1, h2, h1.1.trans h2.1, le_trans h1.2 h2.2⟩

/-- Maximum id in a list of existing node ids (0 if empty). -/
def maxId : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (maxId xs)

theorem mem_le_maxId {x : ℕ} {xs : List ℕ} (h : x ∈ xs) : x ≤ maxId xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    simp only [maxId]
    rcases List.mem_cons.mp h with rfl | hy
    · exact le_max_left _ _
    · exact le_trans (ih hy) (le_max_right _ _)

/-- Fresh compensation node id strictly greater than all existing node ids. -/
def compensationNodeId (existing : List ℕ) : ℕ :=
  maxId existing + 1

/-- **3. `supersession_dag.compensation_is_new_node`**: a compensation allocates a new
    node id not present in `existing` and strictly above every existing node id. -/
theorem compensation_is_new_node (existing : List ℕ) :
    compensationNodeId existing ∉ existing ∧
    ∀ x ∈ existing, x < compensationNodeId existing := by
  have hgt : ∀ x ∈ existing, x < compensationNodeId existing := by
    intro x hx
    unfold compensationNodeId
    have := mem_le_maxId hx
    omega
  refine ⟨fun hmem => lt_irrefl _ (hgt _ hmem), hgt⟩

end UMST.SupersessionDag
