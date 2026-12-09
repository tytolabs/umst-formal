-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: MIT
/-
  UMST-Formal: Urge/ProvenancePreserve.lean

  Meso acting Urge — §17.4 provenance as a type (not prose).
  `Provenance` = UCRS stamp chain + admitted Kleisli DAG head + Landauer witness.
  `preserves : Transition → Provenance → Provenance → Prop` — Excitement `select`
  must respect this by construction (obligation named here; wiring stays open).

  The Landauer witness is a typed value, never `True`: `genesis` before any move, carrying no proposition, or
  `moved t h`, a move `t` with the proof `h` that its erasure is an instance of the erase case of the one predicate,
  `SecondLaw (.erase t.erasure) (.erasure t.erased)` (`admissibleHistoryTransition`, Urge/AdmitKleisli.lean). A moved
  witness prices its move (`witness_prices_erasure`): the work is at least `T · H(erased)`
  (`admissibleHistoryTransition_iff`), and for a uniform bit at least `T ln 2` (`LandauerLaw.landauerBound`), at
  least `k_B T ln 2` in joules (`CostOfInformation.bitErasure_cost`) and at least `k_B T ln2Lower` with the rational
  lower enclosure of `ln 2` (`UnfoldTermination.erase_spend_ge_enclosure`). No witness exists without its spend.
  Adds **zero** Lean `axiom` declarations.
-/

import Urge.AdmitKleisli
import LandauerLaw
import Excitement
import CostOfInformation
import UnfoldTermination

open Real Finset UMST UMST.Core UMST.LandauerLaw UMST.Excitement UMST.Urge.AdmitKleisli

namespace UMST.Urge.ProvenancePreserve

/-- Meso transition carrier (history move with second-law accounting). -/
abbrev Transition := HistoryTransition

/-- The Landauer witness of a provenance: `genesis` (no move yet, carrying no proposition) or `moved t h`, the move
    `t` with the proof `h` that it is admissible under the erase case of the one second law. -/
inductive LandauerWitness where
  | genesis
  | moved (t : Transition) (h : admissibleHistoryTransition t)

/-- The move a witness records: none at genesis. -/
def witnessMove : LandauerWitness → Option Transition
  | .genesis => none
  | .moved t _ => some t

/-- Typed provenance: stamp chain + admitted DAG commit + Landauer witness. -/
structure Provenance where
  ucrsChain     : List Nat
  dagCommit     : Nat
  landauerWitness : LandauerWitness

/-- Empty provenance at genesis commit (no prior stamps, no move witnessed). -/
def genesisProvenance (commitId : Nat) : Provenance where
  ucrsChain := []
  dagCommit := commitId
  landauerWitness := .genesis

/-- §17.4 preservation: post extends stamp chain, aligns DAG endpoints, and carries the move's Landauer witness. -/
def preserves (t : Transition) (prior post : Provenance) : Prop :=
  prior.dagCommit = t.prior.commitId ∧
  post.dagCommit = t.post.commitId ∧
  post.ucrsChain = prior.ucrsChain ++ [prior.dagCommit] ∧
  ∃ hSL : admissibleHistoryTransition t, post.landauerWitness = .moved t hSL

theorem preserves_chain_append (t : Transition) (prior post : Provenance)
    (h : preserves t prior post) :
    post.ucrsChain = prior.ucrsChain ++ [prior.dagCommit] :=
  h.2.2.1

/-- A move that preserves provenance leaves a held witness: the post witness is the moved witness of that move,
    carrying its second-law proof. -/
theorem preserves_witness_retained (t : Transition) (prior post : Provenance)
    (h : preserves t prior post) :
    ∃ hSL : admissibleHistoryTransition t, post.landauerWitness = .moved t hSL :=
  h.2.2.2

/-- **The witness is the second law**: a witness that records a move carries that move's erase instance of the one
    predicate. Genesis records no move. -/
theorem witness_is_second_law (w : LandauerWitness) (t : Transition) (hw : witnessMove w = some t) :
    UMST.ProcessFamily.SecondLaw (.erase t.erasure) (.erasure t.erased) := by
  cases w with
  | genesis => exact absurd hw (by simp [witnessMove])
  | moved t' h =>
    have e : t' = t := Option.some.inj hw
    subst e
    exact h

/-- **The witness prices the erasure**: a witness that records a move bounds the move's work below by `T · H(erased)`;
    when the move erases a uniform bit, by `T ln 2`, by `k_B T ln 2` in joules, and by `k_B T ln2Lower` with the
    rational lower enclosure of `ln 2`. -/
theorem witness_prices_erasure (w : LandauerWitness) (t : Transition) (hw : witnessMove w = some t) :
    shannonEntropy t.erased * t.erasure.bath.bathTemp.val ≤ t.erasure.work ∧
      (t.erased = uniformBinary →
        t.erasure.bath.bathTemp.val * log 2 ≤ t.erasure.work ∧
        kB * t.erasure.bath.bathTemp.val * log 2 ≤ kB * t.erasure.work ∧
        kB * t.erasure.bath.bathTemp.val * ((UMST.UnfoldTermination.ln2Lower : ℚ) : ℝ) ≤ kB * t.erasure.work) := by
  have hSL := witness_is_second_law w t hw
  have hc := (admissibleHistoryTransition_iff t).1 hSL
  have hT := t.erasure.bath.bathTemp.property
  refine ⟨(le_div_iff₀ hT).1 hc, fun hu => ?_⟩
  have hL : t.erasure.work ≥ t.erasure.bath.bathTemp.val * log 2 :=
    landauerBound t.erasure (by show eraseSecondLaw t.erasure uniformBinary; rw [← hu]; exact hSL)
  have hbit : UMST.ProcessFamily.SecondLaw (.erase ⟨t.erasure.bath, t.erasure.work⟩)
      (.transformation (uniformDist (2 ^ 1) (pow_pos two_pos 1)) (diracDist (0 : Fin (2 ^ 1)))) := by
    show shannonEntropy _ - shannonEntropy _ ≤ t.erasure.work / t.erasure.bath.bathTemp.val
    rw [UMST.CostOfInformation.shannonEntropy_uniform, diracEntropy_zero (pow_pos two_pos 1)]
    rw [hu, uniformBinaryEntropy] at hc
    simpa using hc
  have hsi := UMST.CostOfInformation.bitErasure_cost t.erasure.bath t.erasure.work 1 hbit
  have henc := UMST.UnfoldTermination.erase_spend_ge_enclosure t.erasure.bath t.erasure.work 1 1 le_rfl hbit
  refine ⟨hL, ?_, ?_⟩
  · simpa using hsi
  · simpa using henc

/-- The provenance after an admitted move: the stamp chain extended by the prior commit, the DAG at the move's target,
    and the move's witness, built only from the move's second-law proof. -/
def postProvenance (t : Transition) (prior : Provenance) (hSL : admissibleHistoryTransition t) : Provenance where
  ucrsChain := prior.ucrsChain ++ [prior.dagCommit]
  dagCommit := t.post.commitId
  landauerWitness := .moved t hSL

/-- An admissible move from the prior's commit preserves provenance; its second-law proof is the witness. -/
theorem postProvenance_preserves (t : Transition) (prior : Provenance)
    (hPrior : prior.dagCommit = t.prior.commitId) (hSL : admissibleHistoryTransition t) :
    preserves t prior (postProvenance t prior hSL) :=
  ⟨hPrior, rfl, rfl, hSL, rfl⟩

end UMST.Urge.ProvenancePreserve
