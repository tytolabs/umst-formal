-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

import Mathlib.Tactic

/-!
  # UnfoldOpenSystemCategory (`UNFOLD-OPEN-SYSTEM-CATEGORY`)

  Open-system category `𝒪` with dissipative admissibility, sequential composition,
  and power-conserving Dirac interconnection (Laws L2, L4 of
  `UMST_UNFOLD_CROSS_DOMAIN.md`):
  1. Identity open system is admissible (`open_id_admissible`).
  2. Sequential composition of admissible open systems is admissible with additive
     supply rate (`open_comp_admissible`, closure of admissibility).
  3. Parallel tensor product of admissible open systems is admissible
     (`open_parallel_admissible`).
  4. Dirac interconnection (`s₁ + s₂ = 0`) of two admissible open systems yields a
     closed system whose total storage `V₁ + V₂` is non-increasing (`SecondLaw` descent).
-/

namespace UMST.UnfoldOpenSystemCategory

/-- An open thermodynamic step carrying initial/final storage values `(v0, v1)` and
    external supply `supply` (admissible iff `v1 - v0 ≤ supply`). -/
structure OpenStep where
  v0     : ℚ
  v1     : ℚ
  supply : ℚ

/-- Open-system admissibility (dissipation inequality `ΔV ≤ supply`). -/
def stepAdmissible (st : OpenStep) : Prop :=
  st.v1 - st.v0 ≤ st.supply

/-- Identity open step at storage `v` with zero supply. -/
def idStep (v : ℚ) : OpenStep :=
  { v0 := v, v1 := v, supply := 0 }

/-- Sequential composition of two compatible open steps (`st1.v1 = st2.v0`). -/
def seqComp (st1 st2 : OpenStep) : OpenStep :=
  { v0 := st1.v0, v1 := st2.v1, supply := st1.supply + st2.supply }

/-- Parallel tensor product of two open steps (additive storage & supply). -/
def parComp (st1 st2 : OpenStep) : OpenStep :=
  { v0 := st1.v0 + st2.v0, v1 := st1.v1 + st2.v1, supply := st1.supply + st2.supply }

/-- **open_cat.id_admissible**: the identity open step is always admissible. -/
theorem open_id_admissible (v : ℚ) :
    stepAdmissible (idStep v) := by
  simp only [stepAdmissible, idStep]
  linarith

/-- **open_cat.comp_admissible**: sequential composition preserves admissibility. -/
theorem open_comp_admissible (st1 st2 : OpenStep)
    (hMatch : st1.v1 = st2.v0)
    (h1 : stepAdmissible st1) (h2 : stepAdmissible st2) :
    stepAdmissible (seqComp st1 st2) := by
  simp only [stepAdmissible, seqComp] at *
  linarith

/-- **open_cat.parallel_admissible**: parallel product preserves admissibility. -/
theorem open_parallel_admissible (st1 st2 : OpenStep)
    (h1 : stepAdmissible st1) (h2 : stepAdmissible st2) :
    stepAdmissible (parComp st1 st2) := by
  simp only [stepAdmissible, parComp] at *
  linarith

/-- **open_cat.dirac_interconnection_descent**:
    Under a power-conserving Dirac interconnection (`st1.supply + st2.supply = 0`),
    the joint storage `V₁ + V₂` of two admissible open systems is non-increasing
    (`V₁' + V₂' ≤ V₁ + V₂`). -/
theorem dirac_interconnection_descent (st1 st2 : OpenStep)
    (h1 : stepAdmissible st1) (h2 : stepAdmissible st2)
    (hDirac : st1.supply + st2.supply = 0) :
    (parComp st1 st2).v1 ≤ (parComp st1 st2).v0 := by
  have hPar := open_parallel_admissible st1 st2 h1 h2
  simp only [stepAdmissible, parComp] at hPar ⊢
  linarith

/-- **open_cat.seq_assoc**: sequential composition of open steps is associative. -/
theorem open_seq_assoc (a b c : OpenStep) :
    seqComp (seqComp a b) c = seqComp a (seqComp b c) := by
  unfold seqComp
  simp [add_assoc]

end UMST.UnfoldOpenSystemCategory
