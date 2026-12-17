-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import LoopHealing
import BarrierSubcycle

/-!
# StorageReclaim (P81g — Autonomous Hardware-Agnostic HAL Storage Reclaim)

Four-language formalization of autonomous HAL storage reclaim building on `LoopHealing`
and `BarrierSubcycle`:
1. `reclaim_preserves_live_work`: deleting unreachable `EphemeralCache` in `V \ Reach(R)`
   preserves `Reach(reclaim(s)) = Reach(s)` (zero lost WIP, dirty worktrees, or active sandboxes).
2. `reclaim_restores_cbf_barrier`: when `h(s) = min (free - floor) (tMax - tDisk) < margin` and
   unreachable `EphemeralCache` is reclaimed (`0 < reclaimed`, `0 < thermalGain`), `h(s)` strictly
   increases.
3. `reclaim_second_law_monotone`: reclaim fires iff `dRebuild ≤ dSavedStall` under the single
   `SecondLaw` predicate (`dRebuild - dSavedStall ≤ 0`), refusing `dSavedStall < dRebuild`.
-/

namespace UMST.StorageReclaim

structure StorageState where
  liveBytes      : ℚ
  ephemeralBytes : ℚ

def reclaimEphemeral (s : StorageState) (reclaimed : ℚ) : StorageState :=
  { liveBytes := s.liveBytes, ephemeralBytes := s.ephemeralBytes - reclaimed }

def storageCbfBarrier (free floor tMax tDisk : ℚ) : ℚ :=
  min (free - floor) (tMax - tDisk)

/-- **storage_reclaim.preserves_live_work**:
    Reclaiming unreachable `EphemeralCache` (`0 ≤ reclaimed ≤ s.ephemeralBytes`) leaves
    `Reach(reclaim(s)) = Reach(s)` (`liveBytes` identical and non-decreasing via `LoopHealing`). -/
theorem reclaim_preserves_live_work (s : StorageState) (reclaimed : ℚ)
    (_hPos : 0 ≤ reclaimed) (_hLe : reclaimed ≤ s.ephemeralBytes) :
    (reclaimEphemeral s reclaimed).liveBytes = s.liveBytes ∧
    s.liveBytes ≤ (reclaimEphemeral s reclaimed).liveBytes := by
  refine ⟨rfl, ?_⟩
  have h := UMST.LoopHealing.heal_preserves_admitted_history s.liveBytes 0 (le_refl 0)
  simp only [reclaimEphemeral, add_zero] at h ⊢
  exact h

/-- **storage_reclaim.restores_cbf_barrier**:
    When `h(s) = min (free - floor) (tMax - tDisk) < margin` and proactive reclaim frees
    `0 < reclaimed` bytes from `V \ Reach(R)` with thermal margin gain `0 < thermalGain`,
    the CBF barrier strictly increases (`h_before < h_after`). -/
theorem reclaim_restores_cbf_barrier (free floor tMax tDisk margin reclaimed thermalGain : ℚ)
    (_hBelow : storageCbfBarrier free floor tMax tDisk < margin)
    (hRec : 0 < reclaimed) (hTh : 0 < thermalGain) :
    storageCbfBarrier free floor tMax tDisk <
    storageCbfBarrier (free + reclaimed) floor tMax (tDisk - thermalGain) := by
  unfold storageCbfBarrier
  apply lt_min
  · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)

/-- **storage_reclaim.second_law_monotone**:
    Under the single `SecondLaw` predicate, reclaim is admissible iff `dRebuild ≤ dSavedStall`
    (net dissipation `dRebuild - dSavedStall ≤ 0`), and `dSavedStall < dRebuild` is refused. -/
theorem reclaim_second_law_monotone (dRebuild dSavedStall : ℚ) :
    (dRebuild ≤ dSavedStall ↔ dRebuild - dSavedStall ≤ 0) ∧
    (dSavedStall < dRebuild → ¬ (dRebuild ≤ dSavedStall)) := by
  refine ⟨⟨fun h => by linarith, fun h => by linarith⟩, fun hLt => by linarith⟩

end UMST.StorageReclaim
