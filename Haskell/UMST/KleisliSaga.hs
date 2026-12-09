-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | KleisliSaga (FORMAL-KLEISLI-SHORT-CIRCUIT-SAGA):
-- LiquidHaskell refinement twin of Lean/KleisliSaga.lean,
-- Coq/KleisliSaga.v, and Agda/KleisliSaga.agda.

module UMST.KleisliSaga
  ( StageResult (..)
  , bindStage
  , kleisliComp
  , runStages
  , shortCircuitFirstRefusal
  , addAct
  , subUndo
  , actThenUndoIsId
  ) where

data StageResult e s
  = SROk s
  | SRRefused e
  deriving (Eq, Show)

{-@ reflect bindStage @-}
bindStage :: StageResult e a -> (a -> StageResult e b) -> StageResult e b
bindStage (SROk a)      f = f a
bindStage (SRRefused e) _ = SRRefused e

{-@ reflect kleisliComp @-}
kleisliComp :: (a -> StageResult e b) -> (b -> StageResult e c) -> a -> StageResult e c
kleisliComp f g a = bindStage (f a) g

{-@ reflect runStages @-}
runStages :: [s -> StageResult e s] -> StageResult e s -> StageResult e s
runStages []       r = r
runStages (f : fs) r = runStages fs (bindStage r f)

-- | 1. kleisli_saga.short_circuit_first_refusal: Kleisli composition and multi-stage
-- execution short-circuit immediately on the first refusal.
{-@ shortCircuitFirstRefusal
      :: f:(s -> StageResult e s)
      -> g:(s -> StageResult e s)
      -> rest:[s -> StageResult e s]
      -> s:s
      -> e:e
      -> { _ : () | f s == SRRefused e }
      -> { v:() | kleisliComp f g s == SRRefused e
               && runStages rest (SRRefused e) == SRRefused e } @-}
shortCircuitFirstRefusal
  :: (s -> StageResult e s) -> (s -> StageResult e s) -> [s -> StageResult e s]
  -> s -> e -> () -> ()
shortCircuitFirstRefusal _ _ []       _ _ _ = ()
shortCircuitFirstRefusal f g (_ : fs) s e h = shortCircuitFirstRefusal f g fs s e h

-- | Canonical reversible saga step (section + retraction: act ; undo = id).
{-@ reflect addAct @-}
addAct :: Int -> Int -> StageResult Int Int
addAct delta s = SROk (s + delta)

{-@ reflect subUndo @-}
subUndo :: Int -> Int -> Int
subUndo delta s = s - delta

-- | 2. kleisli_saga.act_then_undo_is_id: act followed by undo restores the exact
-- pre-act state (and two-step act1; act2 followed by undo2; undo1 restores s0).
{-@ actThenUndoIsId
      :: d1:Int
      -> d2:Int
      -> s0:Int
      -> s1:{ Int | addAct d1 s0 == SROk s1 }
      -> s2:{ Int | addAct d2 s1 == SROk s2 }
      -> { v:() | subUndo d1 s1 == s0
               && subUndo d1 (subUndo d2 s2) == s0 } @-}
actThenUndoIsId :: Int -> Int -> Int -> Int -> Int -> ()
actThenUndoIsId _ _ _ _ _ = ()
