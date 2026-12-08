-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
/-
  UMST-Formal: FFU/Models.lean

  Relations between a Frugal Foundation Unit and foundation models (FFU-L1-UNIT-LEAN):
    - `ffu_offline_complete`: a unit whose `priors` registry is empty still satisfies
      `unit_step_descends` (foundation models are optional, never required).
    - `fm_selected_no_worse`: selecting over the union of foundation-model candidates,
      physics candidates, and the baseline yields a candidate whose global free energy
      is at most that of every evidence-tagged member.
    - `fm_evidence_return`: a unit consuming the `forecast` spine must return non-empty
      evidence to it (an instance of `empty_return_inadmissible`).

  Zero unproved obligations.
-/

import FFU.Unit

namespace UMST.FFU

open UMST.Core
open UMST.Excitement

/-- **ffu.ffu_offline_complete**: a unit with an empty `priors` registry (`u.ctx.priors = []`)
    still observes, selects, and strictly descends in global free energy. -/
theorem ffu_offline_complete {S : Type} [ThermodynamicSystem ℚ S] [AdmissibleSystem ℚ S]
    [JointThermo ℚ S] (u : FrugalUnit S)
    (_hNoPriors : u.ctx.priors = [])
    (cands : List (Cand (K := ℚ) u.state)) (c : Cand (K := ℚ) u.state)
    (hsel : Excitement.select u.state cands = Sum.inl c) :
    jointFreeEnergy c.tgt + DualLedger.total c.ledger < jointFreeEnergy u.state :=
  unit_step_descends u cands c hsel

/-- **ffu.fm_selected_no_worse**: selection over the union `fmCands ++ physCands ++ baseCands`
    never chooses a candidate worse than any evidence-tagged candidate from the foundation model,
    physics law, or baseline. -/
theorem fm_selected_no_worse {S : Type} [ThermodynamicSystem ℚ S] [AdmissibleSystem ℚ S]
    [JointThermo ℚ S] (src : S)
    (fmCands physCands baseCands : List (Cand (K := ℚ) src))
    (c : Cand (K := ℚ) src)
    (hsel : Excitement.select src (fmCands ++ physCands ++ baseCands) = Sum.inl c) :
    ∀ c' ∈ (fmCands ++ physCands ++ baseCands), c'.evidenceTagged = true →
      candEnergy (src := src) c ≤ candEnergy (src := src) c' :=
  (Excitement.select_minimal src (fmCands ++ physCands ++ baseCands) c hsel).2.2

/-- **ffu.fm_evidence_return**: an admissible unit consuming the `forecast` spine returns
    a non-empty evidence record to `SpineId.forecast`. -/
theorem fm_evidence_return {S : Type} (u : FrugalUnit S)
    (hConsumesFm : SpineId.forecast ∈ u.consumed)
    (hAdm : admissibleUnit u) :
    u.evidenceReturn SpineId.forecast ≠ [] :=
  hAdm SpineId.forecast hConsumesFm

end UMST.FFU
