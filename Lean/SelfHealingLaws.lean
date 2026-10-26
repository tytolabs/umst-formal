-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
/-
  UMST-Formal: SelfHealingLaws.lean

  The two laws that self-healing development rests on (FORMAL-DEFECT-CLASS-STAYS-GATED), stated over what the
  admission kernel computes (umst-adk `learning_laws.rs`, the law-pin check of the learn cycle; the gate composition
  of `Urge/GateBeforeSync.lean`, `gateCheckBeforeSync_iff` and `admit_decomposed`):

  1. A defect class that a gate refuses in every instance stays gated. Once such a gate is composed into the admit
     gate (an event is admitted when the base gate and the class gate both admit it), every history that grows by
     admitted events from a history without an instance carries no instance of the class: the safe set `h = 0`, `h`
     the count of instances, is forward invariant under the composed gate (`gated_class_stays_gated`, from
     `LearningLoop.barrier_forward_invariant` at `γ = 0` applied to the negated count). A recurrence after the gate
     refutes the gate's soundness (`recurrence_refutes_gate`, `recurrence_in_history_refutes_gate`).
  2. A repair that erases `b` bits of defective state spends at least `b k_B T ln2Lower`: the erase case of the one
     predicate `SecondLaw`, priced with the rational lower enclosure `ln2Lower < ln 2`
     (`repair_spend_ge_enclosure`, from `UnfoldTermination.erase_spend_ge_enclosure`, itself from `bitErasure_cost`).
     Two repairs in sequence spend at least the sum of their floors, the chaining of the erase case
     (`repairs_compose_spend`, the shape of `LandauerLaw.secondLaw_sequential_compose` at the enclosed floor).

  Zero `axiom`, zero `sorry`.
-/

import Mathlib.Tactic
import LearningLoopLaws
import UnfoldTermination

open Real UMST.LandauerLaw UMST.ProcessFamily UMST.UnfoldTermination UMST.LearningLoop

namespace UMST.SelfHealing

-- ================================================================
-- 1. A gated defect class stays gated
-- ================================================================

section Gate

variable {E : Type}

/-- A gate `g` refuses every instance of the defect class `D`. -/
def refusesClass (g D : E → Bool) : Prop := ∀ e, D e = true → g e = false

/-- The admit gate with the class gate composed in: both gates must admit the event
    (the shape of `admit_decomposed`: the tick is admitted exactly when each of its gates admits it). -/
def composedAdmit (base g : E → Bool) (e : E) : Bool := base e && g e

/-- The composed gate admits an event exactly when both of its gates do. -/
theorem composedAdmit_iff (base g : E → Bool) (e : E) :
    composedAdmit base g e = true ↔ base e = true ∧ g e = true := by
  simp [composedAdmit]

/-- The instances of the class `D` in a history: the value of `h` of the safe set `h = 0`. -/
def defects (D : E → Bool) : List E → ℕ
  | [] => 0
  | e :: es => (if D e = true then 1 else 0) + defects D es

/-- A history grown by one event gains the event's instance, if it is one. -/
theorem defects_snoc (D : E → Bool) (h : List E) (e : E) :
    defects D (h ++ [e]) = defects D h + (if D e = true then 1 else 0) := by
  induction h with
  | nil => simp [defects]
  | cons x xs ih => simp [defects, ih]; omega

/-- An event the composed gate admits is no instance of a class the class gate refuses. -/
theorem admitted_is_no_instance {base g D : E → Bool} (hr : refusesClass g D) {e : E}
    (hadm : composedAdmit base g e = true) : D e = false := by
  have hg := ((composedAdmit_iff base g e).1 hadm).2
  cases hd : D e
  · rfl
  · rw [hr e hd] at hg; exact absurd hg (by simp)

/-- **Law 1**: once a gate that refuses every instance of a defect class is composed into the admit gate, a history
    that grows by admitted events from a history without an instance carries no instance at any later step. The safe
    set `h = 0` is forward invariant: the negated count `-h` is a barrier of rate `γ = 0` (`barrier_forward_invariant`),
    since an admitted event adds nothing to the count. -/
theorem gated_class_stays_gated {base g D : E → Bool} (hr : refusesClass g D)
    (hist : ℕ → List E) (ev : ℕ → E) (hstep : ∀ k, hist (k + 1) = hist k ++ [ev k])
    (hadm : ∀ k, composedAdmit base g (ev k) = true) (h0 : defects D (hist 0) = 0) :
    ∀ k, defects D (hist k) = 0 := by
  let b : ℕ → ℚ := fun k => -((defects D (hist k) : ℕ) : ℚ)
  have hb : ∀ k, (1 - (0 : ℚ)) * b k ≤ b (k + 1) := by
    intro k
    have hnone : D (ev k) = false := admitted_is_no_instance hr (hadm k)
    have hc : defects D (hist (k + 1)) = defects D (hist k) := by
      rw [hstep k, defects_snoc]; simp [hnone]
    simp only [b, hc]; linarith
  have hb0 : (0 : ℚ) ≤ b 0 := by simp [b, h0]
  intro k
  have hk : (0 : ℚ) ≤ b k := barrier_forward_invariant b (by norm_num) hb hb0 k
  have hle : (((defects D (hist k) : ℕ)) : ℚ) ≤ 0 := by simpa [b] using hk
  exact_mod_cast le_antisymm (by exact_mod_cast hle) (Nat.zero_le _)

/-- **Law 1**: a recurrence after the gate refutes the gate's soundness: if the composed gate admits an instance of
    the class, then the class gate does not refuse every instance. -/
theorem recurrence_refutes_gate {base g D : E → Bool} (e : E)
    (hadm : composedAdmit base g e = true) (hinst : D e = true) : ¬ refusesClass g D := by
  intro hr
  have := admitted_is_no_instance hr hadm
  rw [hinst] at this; exact absurd this (by simp)

/-- **Law 1**: a history that grows by admitted events from a clean history and later carries an instance
    refutes the gate's soundness. -/
theorem recurrence_in_history_refutes_gate {base g D : E → Bool}
    (hist : ℕ → List E) (ev : ℕ → E) (hstep : ∀ k, hist (k + 1) = hist k ++ [ev k])
    (hadm : ∀ k, composedAdmit base g (ev k) = true) (h0 : defects D (hist 0) = 0)
    (k : ℕ) (hk : defects D (hist k) ≠ 0) : ¬ refusesClass g D :=
  fun hr => hk (gated_class_stays_gated hr hist ev hstep hadm h0 k)

end Gate

-- ================================================================
-- 2. A repair spends the enclosed Landauer floor
-- ================================================================

/-- **Law 2**: a repair that erases `b` bits of defective state, as an erasure of `bits ≥ b` bits obeying the erase
    case of `SecondLaw`, spends at least `b k_B T ln2Lower`, `ln2Lower` the rational lower enclosure of `ln 2`. -/
theorem repair_spend_ge_enclosure (bath : HeatBath) (W : ℝ) (b bits : ℕ) (hb : b ≤ bits)
    (h : SecondLaw (.erase ⟨bath, W⟩)
      (.transformation (uniformDist (2 ^ bits) (pow_pos two_pos bits)) (diracDist (0 : Fin (2 ^ bits))))) :
    (b : ℝ) * (kB * bath.bathTemp.val * (ln2Lower : ℝ)) ≤ kB * W :=
  erase_spend_ge_enclosure bath W b bits hb h

/-- **Law 2**: two repairs in sequence at one bath spend at least the sum of their floors. -/
theorem repairs_compose_spend (bath : HeatBath) (W₁ W₂ : ℝ) (b₁ b₂ bits₁ bits₂ : ℕ)
    (hb₁ : b₁ ≤ bits₁) (hb₂ : b₂ ≤ bits₂)
    (h₁ : SecondLaw (.erase ⟨bath, W₁⟩)
      (.transformation (uniformDist (2 ^ bits₁) (pow_pos two_pos bits₁)) (diracDist (0 : Fin (2 ^ bits₁)))))
    (h₂ : SecondLaw (.erase ⟨bath, W₂⟩)
      (.transformation (uniformDist (2 ^ bits₂) (pow_pos two_pos bits₂)) (diracDist (0 : Fin (2 ^ bits₂))))) :
    ((b₁ + b₂ : ℕ) : ℝ) * (kB * bath.bathTemp.val * (ln2Lower : ℝ)) ≤ kB * (W₁ + W₂) := by
  have e₁ := repair_spend_ge_enclosure bath W₁ b₁ bits₁ hb₁ h₁
  have e₂ := repair_spend_ge_enclosure bath W₂ b₂ bits₂ hb₂ h₂
  push_cast
  nlinarith

end UMST.SelfHealing
