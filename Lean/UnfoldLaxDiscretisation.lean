-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
/-
  UMST-Formal: UnfoldLaxDiscretisation.lean

  Costed lax discretisation functor `D_h` (UNFOLD-LAX-DISCRETISATION; Kanal open problem #1;
  laws L4, L5 of UMST_UNFOLD_CROSS_DOMAIN.md and F9 order-free event ledger):

  Every boundary between a continuous physical program and a finite decision carries a typed grade:
    `DiscretisationGrade`: approximation error, Landauer floor, measured energy, and information bits.

  * `lax_compose_assoc` (L4): lax composition `composeGrade` is associative when defects sum,
    so the composition defect travels as a typed grade rather than drifting silently.
  * `lax_grade_honest_compose` (L2 + SecondLaw): composing two honest discretised steps (`floor ≤ measured`,
    bridged to `UnfoldKleisli.Spend.Honest` / `OneInequalitySecondLaw`) yields an honest composite.
  * `lax_defect_bound` (L4): if each step meets its tolerance and the lax composition defect `d ≤ tol_d`,
    the composite error is at most `tol₁ + tol₂ + tol_d`.
  * `refinement_commutes_within_tolerance` (L5): for any true continuous value `y`, coarse `D_h` within `ε_h`
    and refined `D_{h/2}` within `ε_{h/2}` agree within `ε_h + ε_{h/2}` (triangle inequality).
  * `discretised_selection_descends`: if Excitement selects a discretised candidate whose free energy plus
    measured discretisation energy and non-negative approximation error lies strictly below `F_src`, then
    `F_tgt < F_src` strictly.
  * `event_ledger_order_free` (F9): grade addition is commutative and associative, so two linear extensions
    of one causal order produce the exact same total grade.

  Zero unproved obligations.
-/

import UnfoldKleisli

open Real UMST.UnfoldKleisli

namespace UMST.UnfoldLaxDiscretisation

/-- Resource grade carried by the costed lax discretisation functor `D_h`:
    approximation error, Landauer floor [J], measured energy [J], and information bought [bits]. -/
@[ext]
structure DiscretisationGrade where
  approxErr : ℝ
  landauerFloor : ℝ
  measuredEnergy : ℝ
  infoBits : ℝ

/-- Project the thermodynamic spend out of a discretisation grade into `UnfoldKleisli.Spend`. -/
def toSpend (g : DiscretisationGrade) : Spend ℝ :=
  ⟨g.measuredEnergy, g.landauerFloor⟩

/-- A discretisation grade is honest when error, floor, and info are non-negative and
    measured energy meets the Landauer floor (`SecondLaw` / `UnfoldKleisli.Spend.Honest`). -/
def HonestGrade (g : DiscretisationGrade) : Prop :=
  0 ≤ g.approxErr ∧ 0 ≤ g.landauerFloor ∧ 0 ≤ g.infoBits ∧ (toSpend g).Honest

/-- Lax composition of two discretised steps with explicit composition defect `d` (L4):
    `D_h(f ∘ g)` differs from `D_h(f) ∘ D_h(g)` by `d`, carried in `approxErr`. -/
def composeGrade (g₁ g₂ : DiscretisationGrade) (defect : ℝ) : DiscretisationGrade where
  approxErr := g₁.approxErr + g₂.approxErr + defect
  landauerFloor := g₁.landauerFloor + g₂.landauerFloor
  measuredEnergy := g₁.measuredEnergy + g₂.measuredEnergy
  infoBits := g₁.infoBits + g₂.infoBits

/-- Plain monoid addition of grades (zero lax defect; used for order-free event ledger totals). -/
def addGrade (g₁ g₂ : DiscretisationGrade) : DiscretisationGrade :=
  composeGrade g₁ g₂ 0

/-- **L4 Associativity of lax graded composition**: re-associating three discretised steps
    preserves the exact grade when the two composition defects sum to the same total. -/
theorem lax_compose_assoc (g₁ g₂ g₃ : DiscretisationGrade) (d₁ d₂ : ℝ) :
    composeGrade (composeGrade g₁ g₂ d₁) g₃ d₂ =
      composeGrade g₁ (composeGrade g₂ g₃ d₂) d₁ := by
  ext <;> simp [composeGrade] <;> ring

/-- **L2 + SecondLaw closure**: composing two honest discretised steps with a non-negative
    lax composition defect produces an honest composite grade (bridged via `Spend.honest_add`). -/
theorem lax_grade_honest_compose (g₁ g₂ : DiscretisationGrade) (d : ℝ)
    (h₁ : HonestGrade g₁) (h₂ : HonestGrade g₂) (hd : 0 ≤ d) :
    HonestGrade (composeGrade g₁ g₂ d) := by
  rcases h₁ with ⟨he₁, hf₁, hi₁, hs₁⟩
  rcases h₂ with ⟨he₂, hf₂, hi₂, hs₂⟩
  refine ⟨by dsimp [composeGrade]; linarith, by dsimp [composeGrade]; linarith, by dsimp [composeGrade]; linarith, ?_⟩
  have hadd : (toSpend g₁).add (toSpend g₂) = toSpend (composeGrade g₁ g₂ d) := rfl
  rw [← hadd]
  exact Spend.honest_add hs₁ hs₂

/-- **L4 Composition defect bound**: if each step stays within its tolerance and the lax defect
    stays within `tol_d`, the composite approximation error stays within `tol₁ + tol₂ + tol_d`. -/
theorem lax_defect_bound (g₁ g₂ : DiscretisationGrade) (d tol₁ tol₂ tol_d : ℝ)
    (h₁ : g₁.approxErr ≤ tol₁) (h₂ : g₂.approxErr ≤ tol₂) (hd : d ≤ tol_d) :
    (composeGrade g₁ g₂ d).approxErr ≤ tol₁ + tol₂ + tol_d := by
  dsimp [composeGrade]
  linarith

/-- **L5 Refinement commutes within tolerance**: if coarse `y_h` approximates `y_true` within `ε_h`
    and refined `y_half` approximates `y_true` within `ε_half`, then `|y_h - y_half| ≤ ε_h + ε_half`. -/
theorem refinement_commutes_within_tolerance (y_true y_h y_half eps_h eps_half : ℝ)
    (h1 : |y_h - y_true| ≤ eps_h) (h2 : |y_half - y_true| ≤ eps_half) :
    |y_h - y_half| ≤ eps_h + eps_half := by
  have hsplit : y_h - y_half = (y_h - y_true) + (y_true - y_half) := by ring
  rw [hsplit]
  have htri := abs_add_le (y_h - y_true) (y_true - y_half)
  have hsym : |y_true - y_half| = |y_half - y_true| := abs_sub_comm y_true y_half
  linarith

/-- **Discretised Excitement descent**: selecting a discretised candidate whose free energy plus
    measured discretisation energy and approximation error lies strictly below `F_src` strictly
    lowers free energy `F_tgt < F_src` whenever the grade is honest. -/
theorem discretised_selection_descends (F_src F_tgt : ℝ) (g : DiscretisationGrade)
    (hg : HonestGrade g)
    (hwin : F_tgt + g.measuredEnergy + g.approxErr < F_src) :
    F_tgt < F_src := by
  rcases hg with ⟨herr, hfl, _, hhon⟩
  have hmeas : 0 ≤ g.measuredEnergy := le_trans hfl hhon
  linarith

/-- **F9 Order-free event ledger**: grade addition is commutative, so two linear extensions of
    independent causal events yield the exact same total grade. -/
theorem event_ledger_order_free (g₁ g₂ : DiscretisationGrade) :
    addGrade g₁ g₂ = addGrade g₂ g₁ := by
  ext <;> simp [addGrade, composeGrade] <;> ring

end UMST.UnfoldLaxDiscretisation
