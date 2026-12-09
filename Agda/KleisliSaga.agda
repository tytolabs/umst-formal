-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- KleisliSaga (FORMAL-KLEISLI-SHORT-CIRCUIT-SAGA):
-- Exact Agda twin of Lean/KleisliSaga.lean, Coq/KleisliSaga.v,
-- and Haskell/UMST/KleisliSaga.hs.
-- Checked with --safe.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module KleisliSaga where

open import Data.List using (List; []; _∷_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong)

data StageResult (E S : Set) : Set where
  srOk      : S → StageResult E S
  srRefused : E → StageResult E S

bindStage : ∀ {E A B : Set} → StageResult E A → (A → StageResult E B) → StageResult E B
bindStage (srOk a)      f = f a
bindStage (srRefused e) _ = srRefused e

kleisliComp : ∀ {E A B C : Set} → (A → StageResult E B) → (B → StageResult E C) → A → StageResult E C
kleisliComp f g a = bindStage (f a) g

runStages : ∀ {E S : Set} → List (S → StageResult E S) → StageResult E S → StageResult E S
runStages []       r = r
runStages (f ∷ fs) r = runStages fs (bindStage r f)

-- 1. `kleisli_saga.short_circuit_first_refusal`
short-circuit-first-refusal :
  ∀ {E S : Set} (f g : S → StageResult E S) (rest : List (S → StageResult E S))
  (s : S) (e : E) → f s ≡ srRefused e →
  (kleisliComp f g s ≡ srRefused e) × (runStages rest (srRefused e) ≡ srRefused e)
short-circuit-first-refusal f g rest s e hf = h1 , h2 rest
  where
    h1 : kleisliComp f g s ≡ srRefused e
    h1 = cong (λ r → bindStage r g) hf

    h2 : ∀ xs → runStages xs (srRefused e) ≡ srRefused e
    h2 []       = refl
    h2 (_ ∷ xs) = h2 xs

record SagaStep (E S : Set) : Set where
  constructor mkSagaStep
  field
    ssAct        : S → StageResult E S
    ssUndo       : S → S
    ssRetraction : ∀ s s' → ssAct s ≡ srOk s' → ssUndo s' ≡ s

open SagaStep public

applyUndos : ∀ {S : Set} → List (S → S) → S → S
applyUndos []       s = s
applyUndos (u ∷ us) s = applyUndos us (u s)

runSaga : ∀ {E S : Set} → List (SagaStep E S) → S → List (S → S) → StageResult E S × S
runSaga []         s _     = srOk s , s
runSaga (st ∷ rst) s undos with ssAct st s
... | srOk s'     = runSaga rst s' (ssUndo st ∷ undos)
... | srRefused e = srRefused e , applyUndos undos s

runSaga-refusal-restores :
  ∀ {E S : Set} (steps : List (SagaStep E S)) (s s0 : S) (undos : List (S → S)) →
  applyUndos undos s ≡ s0 →
  ∀ e → proj₁ (runSaga steps s undos) ≡ srRefused e →
  proj₂ (runSaga steps s undos) ≡ s0
runSaga-refusal-restores []         _ _  _     _    _ ()
runSaga-refusal-restores (st ∷ rst) s s0 undos hInv e hRef with ssAct st s in hAct
... | srOk s'     = runSaga-refusal-restores rst s' s0 (ssUndo st ∷ undos)
                      (trans (cong (applyUndos undos) (ssRetraction st s s' hAct)) hInv) e hRef
... | srRefused _ = hInv

-- 2. `kleisli_saga.act_then_undo_is_id`
act-then-undo-is-id :
  ∀ {E S : Set} (st : SagaStep E S) (steps : List (SagaStep E S)) (s0 s1 : S) →
  (ssAct st s0 ≡ srOk s1 → ssUndo st s1 ≡ s0) ×
  (∀ e → proj₁ (runSaga steps s0 []) ≡ srRefused e → proj₂ (runSaga steps s0 []) ≡ s0)
act-then-undo-is-id st steps s0 s1 =
  ssRetraction st s0 s1 , runSaga-refusal-restores steps s0 s0 [] refl
