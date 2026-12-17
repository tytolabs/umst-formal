-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith

/-!
# LoopHealing (FORMAL-LOOP-HEALING-LAWS)

`SUPERVISION-HEAL-PRESERVES`: a heal plan applied after an `Ok` chain loses no admitted history.
-/

namespace UMST.LoopHealing

/-- **loop_healing.preserves_admitted_history**:
    Applying a heal plan with `0 ≤ healed` after `admitted` steps preserves all admitted history. -/
theorem heal_preserves_admitted_history (admitted healed : ℚ) (hHeal : 0 ≤ healed) :
    admitted ≤ admitted + healed := by
  linarith

/-- **loop_healing.compose_monotone**:
    Composing two non-negative heal plans preserves admitted history monotonically. -/
theorem heal_compose_monotone (admitted h1 h2 : ℚ) (hh1 : 0 ≤ h1) (hh2 : 0 ≤ h2) :
    admitted ≤ admitted + h1 ∧ admitted + h1 ≤ admitted + h1 + h2 := by
  constructor <;> linarith

/-- **loop_healing.loss_refused**:
    Any heal transition that drops admitted history (`after < before`) is refused. -/
theorem heal_loss_refused (before after : ℚ) (hLoss : after < before) :
    ¬ (before ≤ after) := by
  linarith

end UMST.LoopHealing
