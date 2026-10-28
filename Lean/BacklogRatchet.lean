-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
/-
  UMST-Formal: BacklogRatchet.lean

  The backlog ratchet of `worklist apply` (umst-adk `cell_admission::backlog_ratchet`) in the passive-route form:
  the open-cell count is the potential, and a patch step files `f` cells, removes `r` open cells (supersession or
  drop as covered) and follows `c` closes. The step conserves cells, `o' + r + c = o + f`, and the ratchet admits it
  when `f ≤ r + c`; the dissipation `d` with `f + d = r + c` is then a natural number, non-negative by construction.

  1. `step_nonincreasing`: an admitted step never raises the open count.
  2. `chain_nonincreasing`: over any chain of admitted steps the final open count is at most the starting one, so
     the queue stays bounded by its starting value (the discrete form of Little's law: admitted filings never
     outrun the closes and removals that serve them).
  3. `admits_compose` and `conservation_compose`: two admitted steps applied in turn are one admitted step whose
     counts are the sums, so the map from patches to count deltas is a monoid homomorphism.
  4. `chain_dissipation`: the drop of the open count over a chain equals the summed dissipation of its steps.

  Zero `axiom`, zero `sorry`.
-/

namespace UMST.BacklogRatchet

/-- The ratchet's admission predicate: the filed cells are covered by the removals and the closes. -/
def Admits (f r c : Nat) : Prop := f ≤ r + c

/-- One step conserves cells: the open count after, plus the cells removed and closed, is the open count before
plus the cells filed. -/
def Conserves (o o' f r c : Nat) : Prop := o' + r + c = o + f

theorem step_nonincreasing {o o' f r c : Nat} (ha : Admits f r c) (hc : Conserves o o' f r c) : o' ≤ o := by
  unfold Admits at ha; unfold Conserves at hc; omega

/-- A chain of admitted, conserving steps from open count `o` to open count `o'`, carrying its summed
dissipation `d`. -/
inductive Chain : Nat → Nat → Nat → Prop
  | refl (o : Nat) : Chain o o 0
  | step {o o₁ o₂ d : Nat} (f r c : Nat) :
      Admits f r c → Conserves o o₁ f r c → Chain o₁ o₂ d → Chain o o₂ (d + (r + c - f))

theorem chain_dissipation {o o' d : Nat} (h : Chain o o' d) : o' + d = o := by
  induction h with
  | refl o => omega
  | step f r c ha hc _ ih => unfold Admits at ha; unfold Conserves at hc; omega

theorem chain_nonincreasing {o o' d : Nat} (h : Chain o o' d) : o' ≤ o := by
  have := chain_dissipation h; omega

theorem admits_compose {f₁ r₁ c₁ f₂ r₂ c₂ : Nat} (h₁ : Admits f₁ r₁ c₁) (h₂ : Admits f₂ r₂ c₂) :
    Admits (f₁ + f₂) (r₁ + r₂) (c₁ + c₂) := by
  unfold Admits at *; omega

theorem conservation_compose {o₀ o₁ o₂ f₁ r₁ c₁ f₂ r₂ c₂ : Nat}
    (h₁ : Conserves o₀ o₁ f₁ r₁ c₁) (h₂ : Conserves o₁ o₂ f₂ r₂ c₂) :
    Conserves o₀ o₂ (f₁ + f₂) (r₁ + r₂) (c₁ + c₂) := by
  unfold Conserves at *; omega

end UMST.BacklogRatchet
