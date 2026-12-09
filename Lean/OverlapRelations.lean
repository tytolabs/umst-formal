-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
/-
  OverlapRelations (FORMAL-OVERLAP-RELATIONS):
  Three structural relations on UMST artefacts/items:
  1. `duplicate_equivalence`: `Duplicate key a b := key a = key b` is an equivalence relation
     (reflexive, symmetric, transitive).
  2. `composes_preorder`: `Composes cap a b := ∀ k, cap a k → cap b k` is a preorder
     (reflexive, transitive).
  3. `functional_overlap_symmetric`: a symmetric scored overlap relation
     `FunctionalOverlap score τ a b := τ ≤ score a b` (for symmetric `score`) is symmetric,
     and `functional_overlap_not_transitive` exhibits an explicit 3-element counterexample
     showing it is not transitive in general.

  Zero custom axioms.
-/

import Mathlib.Data.Rat.Init
import Mathlib.Tactic

namespace UMST.OverlapRelations

/-- Duplicate relation induced by a canonical key function. -/
def Duplicate {α κ : Type*} (key : α → κ) (a b : α) : Prop :=
  key a = key b

/-- **1. `overlap.duplicate_equivalence`**: `Duplicate key` is an equivalence relation. -/
theorem duplicate_equivalence {α κ : Type*} (key : α → κ) :
    Equivalence (Duplicate key) where
  refl _ := rfl
  symm h := h.symm
  trans h1 h2 := h1.trans h2

/-- Composes preorder: `a` composes into `b` when every requirement of `a` is met by `b`. -/
def Composes {α β : Type*} (cap : α → β → Prop) (a b : α) : Prop :=
  ∀ k, cap a k → cap b k

/-- **2. `overlap.composes_preorder`**: `Composes cap` is reflexive and transitive (a preorder). -/
theorem composes_preorder {α β : Type*} (cap : α → β → Prop) :
    (∀ a, Composes cap a a) ∧
    (∀ a b c, Composes cap a b → Composes cap b c → Composes cap a c) :=
  ⟨fun _ _ hk => hk, fun _ _ _ hab hbc k hk => hbc k (hab k hk)⟩

/-- Symmetric scored functional-overlap relation at threshold `τ`. -/
def FunctionalOverlap {α : Type*} (score : α → α → ℚ) (τ : ℚ) (a b : α) : Prop :=
  τ ≤ score a b

/-- **3. `overlap.functional_overlap_symmetric`**: when `score` is symmetric,
    `FunctionalOverlap score τ` is symmetric, and there exists a symmetric score on
    `Fin 3` whose thresholded overlap relation is NOT transitive. -/
theorem functional_overlap_symmetric {α : Type*} (score : α → α → ℚ)
    (hsym : ∀ a b, score a b = score b a) (τ : ℚ) :
    (∀ a b, FunctionalOverlap score τ a b → FunctionalOverlap score τ b a) ∧
    ∃ (s : Fin 3 → Fin 3 → ℚ),
      (∀ x y, s x y = s y x) ∧
      FunctionalOverlap s 1 0 1 ∧
      FunctionalOverlap s 1 1 2 ∧
      ¬ FunctionalOverlap s 1 0 2 := by
  refine ⟨fun a b h => by unfold FunctionalOverlap at *; rw [hsym b a]; exact h, ?_⟩
  let s : Fin 3 → Fin 3 → ℚ := fun x y =>
    if (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) then 0 else 1
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · intro x y
    dsimp only [s]
    by_cases h1 : (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0)
    · have h2 : (y = 0 ∧ x = 2) ∨ (y = 2 ∧ x = 0) := by tauto
      simp [h1, h2]
    · have h2 : ¬ ((y = 0 ∧ x = 2) ∨ (y = 2 ∧ x = 0)) := by tauto
      simp [h1, h2]
  · unfold FunctionalOverlap; dsimp only [s]; decide
  · unfold FunctionalOverlap; dsimp only [s]; decide
  · unfold FunctionalOverlap; dsimp only [s]; decide

end UMST.OverlapRelations
