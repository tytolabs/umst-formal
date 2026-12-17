-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

import Mathlib.Tactic

/-!
  # Pareto (`SEL-L2-PARETO-LEAN`)

  Exact Pareto dominance and non-dominated front laws over `ℚ × ℚ`:
  1. `paretoDom_irrefl_trans`: strict Pareto dominance is irreflexive and transitive.
  2. `paretoFront_antichain`: no member of `paretoFront xs` dominates another.
  3. `paretoFront_complete`: every candidate in `xs` is either on the front or
     dominated by some member of `paretoFront xs`.
  4. `paretoFront_perm`: permutation invariance of front membership.
  5. `lexWinner_mem_paretoFront`: any lexicographic minimizer of `xs` belongs to
     `paretoFront xs`.
-/

namespace UMST.Pareto

/-- Two-objective candidate point over exact rationals (minimisation convention). -/
abbrev Obj2 := ℚ × ℚ

/-- Strict Pareto dominance: `a` dominates `b` iff `a ≤ b` componentwise and strictly
    better in at least one coordinate. -/
def paretoDom (a b : Obj2) : Prop :=
  a.1 ≤ b.1 ∧ a.2 ≤ b.2 ∧ (a.1 < b.1 ∨ a.2 < b.2)

private instance : DecidableRel paretoDom := fun a b => by
  unfold paretoDom
  infer_instance

/-- Boolean decision procedure for strict Pareto dominance. -/
def paretoDomBool (a b : Obj2) : Bool :=
  decide (paretoDom a b)

/-- Non-dominated front of a finite candidate list `xs`. -/
def paretoFront (xs : List Obj2) : List Obj2 :=
  xs.filter (fun x => !xs.any (fun y => paretoDomBool y x))

private theorem mem_paretoFront_iff {xs : List Obj2} {x : Obj2} :
    x ∈ paretoFront xs ↔ x ∈ xs ∧ ∀ y ∈ xs, ¬ paretoDom y x := by
  simp [paretoFront, paretoDomBool]

/-- **pareto.dom_irrefl_trans**: strict Pareto dominance is irreflexive and transitive. -/
theorem paretoDom_irrefl_trans :
    (∀ a : Obj2, ¬ paretoDom a a) ∧
    (∀ a b c : Obj2, paretoDom a b → paretoDom b c → paretoDom a c) := by
  constructor
  · intro a ⟨_, _, h⟩
    rcases h with h1 | h2
    · exact lt_irrefl _ h1
    · exact lt_irrefl _ h2
  · intro a b c ⟨hab1, hab2, hab⟩ ⟨hbc1, hbc2, hbc⟩
    refine ⟨le_trans hab1 hbc1, le_trans hab2 hbc2, ?_⟩
    rcases hab with h1 | h2
    · exact Or.inl (lt_of_lt_of_le h1 hbc1)
    · exact Or.inr (lt_of_lt_of_le h2 hbc2)

/-- **pareto.front_antichain**: no member of `paretoFront xs` dominates another member. -/
theorem paretoFront_antichain (xs : List Obj2) (a b : Obj2)
    (ha : a ∈ paretoFront xs) (hb : b ∈ paretoFront xs) :
    ¬ paretoDom a b := by
  rw [mem_paretoFront_iff] at ha hb
  exact hb.2 a ha.1

private theorem filter_length_le_of_imp {α : Type} (p q : α → Bool)
    (h : ∀ a, p a = true → q a = true) :
    ∀ xs : List α, (xs.filter p).length ≤ (xs.filter q).length
  | [] => Nat.le_refl 0
  | a :: tl => by
    have ih := filter_length_le_of_imp p q h tl
    cases hp : p a
    · cases hq : q a <;> simp [List.filter, hp, hq] <;> omega
    · have hq : q a = true := h a hp
      simp [List.filter, hp, hq]
      omega

private theorem filter_length_lt_of_imp {α : Type} (p q : α → Bool)
    (h : ∀ a, p a = true → q a = true) :
    ∀ xs : List α, ∀ y ∈ xs, p y = false → q y = true →
      (xs.filter p).length < (xs.filter q).length
  | [], _, hy, _, _ => nomatch hy
  | a :: tl, y, hy, hpy, hqy => by
    rcases List.mem_cons.mp hy with rfl | htl
    · have hle := filter_length_le_of_imp p q h tl
      simp [List.filter, hpy, hqy]
      omega
    · have ih := filter_length_lt_of_imp p q h tl y htl hpy hqy
      cases hp : p a
      · cases hq : q a <;> simp [List.filter, hp, hq] <;> omega
      · have hq : q a = true := h a hp
        simp [List.filter, hp, hq]
        omega

private theorem exists_front_dominating_aux :
    ∀ (k : ℕ) (xs : List Obj2) (x : Obj2),
      x ∈ xs →
      (xs.filter (fun y => paretoDomBool y x)).length ≤ k →
      x ∈ paretoFront xs ∨ ∃ y ∈ paretoFront xs, paretoDom y x
  | 0, xs, x, hx, hlen => by
    left
    rw [mem_paretoFront_iff]
    refine ⟨hx, fun y hy hdom => ?_⟩
    have hmem : y ∈ xs.filter (fun z => paretoDomBool z x) := by
      simp [paretoDomBool, hy, hdom]
    have hpos : 0 < (xs.filter (fun z => paretoDomBool z x)).length :=
      List.length_pos_of_mem hmem
    omega
  | k + 1, xs, x, hx, hlen => by
    by_cases hFront : ∀ y ∈ xs, ¬ paretoDom y x
    · left
      exact mem_paretoFront_iff.mpr ⟨hx, hFront⟩
    · push_neg at hFront
      obtain ⟨y, hy, hyx⟩ := hFront
      have hSub :
          (xs.filter (fun z => paretoDomBool z y)).length <
            (xs.filter (fun z => paretoDomBool z x)).length := by
        apply filter_length_lt_of_imp
          (fun z => paretoDomBool z y)
          (fun z => paretoDomBool z x)
          (fun z hz => by
            simp only [paretoDomBool, decide_eq_true_eq] at hz ⊢
            exact paretoDom_irrefl_trans.2 z y x hz hyx)
          xs y hy
        · simp [paretoDomBool, paretoDom_irrefl_trans.1 y]
        · simp [paretoDomBool, hyx]
      have hRec := exists_front_dominating_aux k xs y hy (by omega)
      rcases hRec with hyFront | ⟨z, hzFront, hzy⟩
      · exact Or.inr ⟨y, hyFront, hyx⟩
      · exact Or.inr ⟨z, hzFront, paretoDom_irrefl_trans.2 z y x hzy hyx⟩

/-- **pareto.front_complete**: every candidate `x ∈ xs` is either in `paretoFront xs`
    or strictly dominated by some member of `paretoFront xs`. -/
theorem paretoFront_complete (xs : List Obj2) (x : Obj2) (hx : x ∈ xs) :
    x ∈ paretoFront xs ∨ ∃ y ∈ paretoFront xs, paretoDom y x :=
  exists_front_dominating_aux (xs.filter (fun z => paretoDomBool z x)).length xs x hx le_rfl

/-- **pareto.front_perm**: permutation invariance — permuting `xs` preserves membership
    in `paretoFront`. -/
theorem paretoFront_perm (xs ys : List Obj2) (hPerm : xs.Perm ys) (x : Obj2) :
    x ∈ paretoFront xs ↔ x ∈ paretoFront ys := by
  simp only [mem_paretoFront_iff]
  constructor
  · rintro ⟨hx, hnd⟩
    exact ⟨hPerm.subset hx, fun y hy => hnd y (hPerm.symm.subset hy)⟩
  · rintro ⟨hx, hnd⟩
    exact ⟨hPerm.symm.subset hx, fun y hy => hnd y (hPerm.subset hy)⟩

/-- Lexicographic order `a ≤_lex b` on `ℚ × ℚ`. -/
def lexLe (a b : Obj2) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

/-- **pareto.lex_winner_mem_front**: any lexicographic minimizer of `xs` belongs to
    `paretoFront xs`. -/
theorem lexWinner_mem_paretoFront (xs : List Obj2) (w : Obj2)
    (hw : w ∈ xs) (hMin : ∀ y ∈ xs, lexLe w y) :
    w ∈ paretoFront xs := by
  rw [mem_paretoFront_iff]
  refine ⟨hw, fun y hy ⟨hy1, hy2, hStrict⟩ => ?_⟩
  rcases hMin y hy with hlt | ⟨heq, hle⟩
  · linarith
  · rcases hStrict with h1 | h2 <;> linarith

end UMST.Pareto
