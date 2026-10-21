-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
/-
  UMST-Formal: GSetFold.lean

  The append-only fold of the Live Board's ledger rows is a grow-only set. A row names its id and the ids it
  references; the state of a ledger is the set of its rows (`fold`, the left fold of `insert` from the empty set).
  The laws the board's fold relies on:

  1. `fold_order_free`: any permutation of the rows folds to the same state.
  2. `fold_preserves_validity`: a property every appended row has, every row of the state has.
  3. `pending_resolves_monotone`: a reference is pending while its target is absent from the state; a target that
     has arrived stays arrived in every larger state, so a pending reference resolves monotonically, and the
     pending set of a fold does not depend on the order of the rows.
  4. `fold_append_join`: the fold is a monoid homomorphism from row lists under append to states under union, with
     `fold [] = ∅`, extending `LearningLoop.fold_append` from counts under addition to the grow-only set under union.

  Zero `axiom`, zero `sorry`.
-/

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Tactic

namespace UMST.GSetFold

/-- A ledger row: its id and the ids of the rows it references. -/
abbrev Row := ℕ × List ℕ

/-- The state of a ledger: a grow-only set of rows. -/
abbrev State := Finset Row

/-- Appending one row (the only operation of the fold). -/
def insertRow (s : State) (r : Row) : State := insert r s

/-- The fold of a list of rows: the left fold of `insertRow` from the empty set. -/
def fold (xs : List Row) : State := xs.foldl insertRow ∅

theorem foldl_insertRow (s : State) (xs : List Row) : xs.foldl insertRow s = s ∪ xs.toFinset := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, insertRow, List.toFinset_cons]
    ext r
    simp [Finset.mem_union, Finset.mem_insert]

theorem fold_eq_toFinset (xs : List Row) : fold xs = xs.toFinset := by
  simp [fold, foldl_insertRow]

theorem mem_fold {xs : List Row} {r : Row} : r ∈ fold xs ↔ r ∈ xs := by
  simp [fold_eq_toFinset]

/-- **Law 1**: any reordering of the rows folds to the same state. -/
theorem fold_order_free {xs ys : List Row} (h : xs.Perm ys) : fold xs = fold ys := by
  ext r
  rw [mem_fold, mem_fold]
  exact h.mem_iff

/-- **Law 2**: a property every appended row has, every row of the state has. -/
theorem fold_preserves_validity (P : Row → Prop) {xs : List Row} (h : ∀ r ∈ xs, P r) :
    ∀ r ∈ fold xs, P r := fun r hr => h r (mem_fold.mp hr)

/-- The ids a state holds. -/
def ids (s : State) : Finset ℕ := s.image Prod.fst

/-- The references of a state whose target row is absent. -/
def pending (s : State) : Finset ℕ :=
  (s.biUnion fun r => r.2.toFinset).filter fun t => t ∉ ids s

/-- **Law 3**: a reference whose target has arrived is no longer pending in any larger state, and the pending set
    of a fold does not depend on the order of the rows. -/
theorem pending_resolves_monotone :
    (∀ (s s' : State) (t : ℕ), s ⊆ s' → t ∈ ids s → t ∉ pending s') ∧
      (∀ xs ys : List Row, xs.Perm ys → pending (fold xs) = pending (fold ys)) := by
  refine ⟨fun s s' t hs ht => ?_, fun xs ys h => by rw [fold_order_free h]⟩
  have : t ∈ ids s' := by
    unfold ids at *
    rcases Finset.mem_image.mp ht with ⟨r, hr, rfl⟩
    exact Finset.mem_image.mpr ⟨r, hs hr, rfl⟩
  simp [pending, this]

/-- **Law 4**: the fold is a monoid homomorphism from row lists under append to states under union. -/
theorem fold_append_join (xs ys : List Row) :
    fold (xs ++ ys) = fold xs ∪ fold ys ∧ fold [] = ∅ := by
  refine ⟨?_, rfl⟩
  simp [fold_eq_toFinset, List.toFinset_append]

end UMST.GSetFold
