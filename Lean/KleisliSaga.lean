-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
/-
  KleisliSaga (FORMAL-KLEISLI-SHORT-CIRCUIT-SAGA):
  The protocol's stage chain is a Kleisli composition over `Except E` (typed
  refusal) that short-circuits on the first refusal, and whose compensations
  are exact retractions of their acts (`act ; undo = id`, never a recovery
  choice):
    1. `short_circuit_first_refusal`: Kleisli composition `f >=> g` (and any
       multi-stage chain `runChain`) short-circuits on the first refusal `err e`
       without executing subsequent stages.
    2. `act_then_undo_is_id`: for any `SagaStep` whose `undo` is a retraction
       of `act` (`act s = ok s' → undo s' = s`), running a prefix of successful
       steps followed by their collected undos in reverse order restores the
       exact pre-act state `s`.

  Zero custom axioms.
-/

import Mathlib.Tactic

namespace UMST.KleisliSaga

/-- Outcome of a single protocol stage: either `ok s` or a typed refusal `refused e`. -/
inductive StageResult (E S : Type*) where
  | ok : S → StageResult E S
  | refused : E → StageResult E S
  deriving DecidableEq, Repr

/-- Kleisli bind on `StageResult`. -/
def bindStage {E A B : Type*} (r : StageResult E A) (f : A → StageResult E B) : StageResult E B :=
  match r with
  | .ok a => f a
  | .refused e => .refused e

/-- Kleisli composition of two stages. -/
def kleisliComp {E A B C : Type*}
    (f : A → StageResult E B) (g : B → StageResult E C) (a : A) : StageResult E C :=
  bindStage (f a) g

/-- Run a list of stages sequentially from an initial `StageResult`. -/
def runStages {E S : Type*} : List (S → StageResult E S) → StageResult E S → StageResult E S
  | [], r => r
  | f :: fs, r => runStages fs (bindStage r f)

/-- **1. `kleisli_saga.short_circuit_first_refusal`**: Kleisli composition and multi-stage
    execution short-circuit immediately on the first typed refusal `refused e`. -/
theorem short_circuit_first_refusal {E S : Type*}
    (f g : S → StageResult E S) (rest : List (S → StageResult E S))
    (s : S) (e : E) (hf : f s = .refused e) :
    kleisliComp f g s = .refused e ∧
    runStages rest (.refused e) = .refused e := by
  refine ⟨?_, ?_⟩
  · unfold kleisliComp bindStage
    rw [hf]
  · induction rest with
    | nil => rfl
    | cons _ fs ih => simpa [runStages, bindStage] using ih

/-- A saga step pairs an `act` with its retraction `undo` (`act ; undo = id`). -/
structure SagaStep (E S : Type*) where
  act : S → StageResult E S
  undo : S → S
  retraction : ∀ s s', act s = .ok s' → undo s' = s

/-- Execute a saga chain, collecting undos in reverse order; on refusal, run all
    collected undos to restore the pre-act state. -/
def runSaga {E S : Type*} : List (SagaStep E S) → S → List (S → S) → StageResult E S × S
  | [], s, _ => (.ok s, s)
  | st :: rest, s, undos =>
    match st.act s with
    | .ok s' => runSaga rest s' (st.undo :: undos)
    | .refused e => (.refused e, undos.foldl (fun acc u => u acc) s)

/-- Helper: if `undos` restores `s` back to `s0`, then `runSaga` on refusal restores `s0`. -/
theorem runSaga_refusal_restores {E S : Type*}
    (steps : List (SagaStep E S)) (s s0 : S) (undos : List (S → S))
    (hInv : undos.foldl (fun acc u => u acc) s = s0) :
    ∀ e, (runSaga steps s undos).1 = .refused e → (runSaga steps s undos).2 = s0 := by
  induction steps generalizing s undos with
  | nil =>
    intro e h
    simp [runSaga] at h
  | cons st rest ih =>
    intro e h
    dsimp only [runSaga] at h ⊢
    cases hact : st.act s with
    | ok s' =>
      simp only [hact] at h ⊢
      exact ih s' (st.undo :: undos) (by simp only [List.foldl_cons, st.retraction s s' hact, hInv]) e h
    | refused e' =>
      simp only [hact] at h ⊢
      exact hInv

/-- **2. `kleisli_saga.act_then_undo_is_id`**: a single step's `act ; undo = id`, and any
    multi-step saga that refuses at any stage restores the exact pre-act state `s0`. -/
theorem act_then_undo_is_id {E S : Type*}
    (st : SagaStep E S) (steps : List (SagaStep E S)) (s0 s1 : S) :
    (st.act s0 = .ok s1 → st.undo s1 = s0) ∧
    (∀ e, (runSaga steps s0 []).1 = .refused e → (runSaga steps s0 []).2 = s0) :=
  ⟨st.retraction s0 s1, runSaga_refusal_restores steps s0 s0 [] rfl⟩

end UMST.KleisliSaga
