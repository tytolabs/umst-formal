-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- Twin of Lean/Urge/Supervision.lean, Coq/UrgeSupervision.v and Agda/UrgeSupervision.agda:
-- 5-phase supervision loop and local vs offline transport admissibility.
-- Checked SAFE by LiquidHaskell when the cabal library liquid-twins builds.
module UMST.UrgeSupervision
  ( TransportChannel (..)
  , canCarry
  , SupervisionPhase (..)
  , SupervisionTier (..)
  , budgetUs
  , phaseOrder
  , phaseLen
  , phaseOrder_len
  , localCycleAdmissible
  , local_admissible
  , offline_inadmissible
  ) where

data TransportChannel = ChLocal | ChGit | ChMesh | ChRemote | ChOffline
  deriving (Eq, Show)

{-@ reflect canCarry @-}
canCarry :: TransportChannel -> Bool
canCarry ChOffline = False
canCarry _ = True

data SupervisionPhase = Observe | Reconcile | SelfHeal | Verify | RecordPhase
  deriving (Eq, Show)

data SupervisionTier = Fast | Slow
  deriving (Eq, Show)

{-@ reflect budgetUs @-}
budgetUs :: SupervisionTier -> Int
budgetUs Fast = 100000
budgetUs Slow = 1000000

{-@ reflect phaseOrder @-}
phaseOrder :: [SupervisionPhase]
phaseOrder = [Observe, Reconcile, SelfHeal, Verify, RecordPhase]

{-@ reflect phaseLen @-}
phaseLen :: [SupervisionPhase] -> Int
phaseLen [] = 0
phaseLen (_ : xs) = 1 + phaseLen xs

{-@ phaseOrder_len :: { phaseLen phaseOrder == 5 } @-}
phaseOrder_len :: ()
phaseOrder_len = ()

{-@ reflect localCycleAdmissible @-}
localCycleAdmissible :: TransportChannel -> Bool
localCycleAdmissible = canCarry

{-@ local_admissible :: { localCycleAdmissible ChLocal } @-}
local_admissible :: ()
local_admissible = ()

{-@ offline_inadmissible :: { not (localCycleAdmissible ChOffline) } @-}
offline_inadmissible :: ()
offline_inadmissible = ()
