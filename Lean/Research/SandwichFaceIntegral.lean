-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
/-
  UMST-Formal: Research/SandwichFaceIntegral.lean

  A Mathlib-only bridge from the rational face-integral identity of `Composite/Sandwich.lean` (`face_integral`) to
  the interval integral of Mathlib over the reals. No mechanism relies on it: no parity row, consumer or runtime
  constant names it, and it sits outside the four-language core (Coq, Agda and Haskell carry no counterpart,
  because the interval integral is a Mathlib object). It is a default target of the `Research` library
  (`research_libraries.json`), so `lake build` keeps it machine-checked.
-/

import Mathlib.Analysis.SpecialFunctions.Integrals
import Composite.Sandwich

open UMST.Composite.Sandwich

namespace UMST.Research.SandwichFaceIntegral

/-- The interval integral of Mathlib over the reals: `2·E·∫ z² dz` over the face `[d/2 − t/2, d/2 + t/2]` is the
    bending rigidity `E·t·d²/2 + E·t³/6`. -/
theorem face_integral_interval (E t d : ℝ) :
    2 * E * ∫ z in (d / 2 - t / 2)..(d / 2 + t / 2), z ^ 2 = bendingRigidity E t d := by
  rw [integral_pow]
  unfold bendingRigidity
  push_cast
  ring

end UMST.Research.SandwichFaceIntegral
