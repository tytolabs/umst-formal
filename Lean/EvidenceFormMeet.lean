-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
/-
  UMST-Formal: EvidenceFormMeet.lean

  The meet of the charter's seven evidence forms (Derived, Bounded, Measured, Cited, Policy, Definition,
  Absent): a total function on form tags whose order places Bounded below Derived and above Cited and Measured.
  The meet is the weaker form (the lower rank); idempotent, commutative and associative laws hold on all seven.
  Zero `axiom`, zero `sorry`.
-/

namespace UMST.EvidenceFormMeet

/-- The seven evidence forms of the constants discipline (charter section 3), as tags. -/
inductive EvidenceForm where
  | derived | bounded | measured | cited | policy | definition | absent
  deriving DecidableEq, Repr

/-- Height in the evidence lattice: weaker forms have smaller rank. Bounded sits below Derived and above Cited and Measured. -/
def rank : EvidenceForm → Nat
  | .absent => 0
  | .definition => 1
  | .policy => 2
  | .cited => 3
  | .measured => 4
  | .bounded => 5
  | .derived => 6

/-- The meet (greatest lower bound): the weaker of the two forms. -/
def meet (a b : EvidenceForm) : EvidenceForm :=
  if rank a ≤ rank b then a else b

theorem bounded_below_derived : rank EvidenceForm.bounded < rank EvidenceForm.derived := by decide

theorem bounded_above_cited : rank EvidenceForm.cited < rank EvidenceForm.bounded := by decide

theorem bounded_above_measured : rank EvidenceForm.measured < rank EvidenceForm.bounded := by decide

/-- **evidence_form.meet_idempotent**: meet is idempotent on every form. -/
theorem meet_idempotent (f : EvidenceForm) : meet f f = f := by
  cases f <;> simp [meet, rank]

/-- **evidence_form.meet_commutative**: meet is commutative on every pair of forms. -/
theorem meet_commutative (a b : EvidenceForm) : meet a b = meet b a := by
  cases a <;> cases b <;> rfl

/-- **evidence_form.meet_associative**: meet is associative on every triple of forms. -/
theorem meet_associative (a b c : EvidenceForm) : meet (meet a b) c = meet a (meet b c) := by
  cases a <;> cases b <;> cases c <;> rfl

end UMST.EvidenceFormMeet
