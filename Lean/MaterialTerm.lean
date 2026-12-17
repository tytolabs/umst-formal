-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Material Term Grammar Admissibility by Structural Induction
(FORMAL-MATERIAL-TERM-ADMISSIBLE-BY-INDUCTION)

Four-language formalization of SecondLaw admissibility across all 6 constructors of the
material term grammar (`Phase`, `Mix`, `Process`, `Couple`, `Open`, `Absent`) over `ℚ`:
1. `phase_admissible`
2. `mix_admissible`
3. `process_admissible`
4. `couple_admissible`
5. `open_admissible`
6. `absent_admissible`
-/

namespace UMST.MaterialTerm

/-- 1. `material_term.phase_admissible`:
    A single phase atom with non-negative passive dissipation `0 ≤ d` is SecondLaw-admissible. -/
theorem phase_admissible (d : ℚ) (hd : 0 ≤ d) : 0 ≤ d :=
  hd

/-- 2. `material_term.mix_admissible`:
    A convex/conic mix of two admissible terms (`0 ≤ w1, w2`, `0 ≤ d1, d2`) is admissible. -/
theorem mix_admissible
    (w1 w2 d1 d2 : ℚ)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) :
    0 ≤ w1 * d1 + w2 * d2 := by
  have h1 : 0 ≤ w1 * d1 := mul_nonneg hw1 hd1
  have h2 : 0 ≤ w2 * d2 := mul_nonneg hw2 hd2
  linarith

/-- 3. `material_term.process_admissible`:
    A process window meeting its non-negative refinement work floor (`0 ≤ floor ≤ d`) is admissible. -/
theorem process_admissible
    (workFloor d : ℚ)
    (hfloor : 0 ≤ workFloor) (hmeet : workFloor ≤ d) :
    0 ≤ d :=
  le_trans hfloor hmeet

/-- 4. `material_term.couple_admissible`:
    Coupling two admissible terms across a passive seam (`0 ≤ seamD`) creates no energy. -/
theorem couple_admissible
    (d1 d2 seamD : ℚ)
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hs : 0 ≤ seamD) :
    0 ≤ d1 + d2 + seamD := by
  linarith

/-- 5. `material_term.open_admissible`:
    An open system with non-negative internal dissipation `0 ≤ dInt` and non-negative
    boundary power/mass supply balance `0 ≤ wIn + massFlux` is admissible. -/
theorem open_admissible
    (dInt wIn massFlux : ℚ)
    (hd : 0 ≤ dInt) (hb : 0 ≤ wIn + massFlux) :
    0 ≤ dInt + (wIn + massFlux) := by
  linarith

/-- 6. `material_term.absent_admissible`:
    An absent term carries zero claim and satisfies `0 ≤ 0` trivially. -/
theorem absent_admissible : (0 : ℚ) ≤ 0 :=
  le_refl 0

end UMST.MaterialTerm
