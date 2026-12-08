-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- Twin of Lean/Urge/CompactionComposite.lean, Coq/UrgeCompactionComposite.v and
-- Agda/UrgeCompactionComposite.agda: compaction as composite Excitement arrow paying MI
-- and retaining its derivation chain. Checked SAFE by LiquidHaskell.
module UMST.UrgeCompactionComposite
  ( CompactionCompositeRefusal (..)
  , CompactionCompositeResult (..)
  , CompositeCompactionAttempt (..)
  , retainsChain
  , retainsChainBool
  , retainsChainBool_true_iff
  , miPaid
  , miPaidBool
  , miPaidBool_true_iff
  , miPaid_intro
  , evaluateCompactionAttempt
  , gateCompactionMiRefuseDelete
  , landauerBridgeMiPaidWhenNonzero
  , compactionComposeAssocInherited
  ) where

import UMST.UrgeCompactionAsArrow
  ( DerivationChainWitness (..)
  , MiPaymentWitness (..)
  , retainsChain
  , retainsChainBool
  , retainsChainBool_true_iff
  , miPaid
  , miPaidBool
  , miPaidBool_true_iff
  , landauerBridgeMiPaidWhenNonzero
  , compactionComposeAssocInherited
  )

{-@ miPaid_intro :: m:MiPaymentWitness -> {_:() | 0 < miPaidBits m} -> {_:() | miRequiredBits m <= miPaidBits m}
      -> { miPaid m } @-}
miPaid_intro :: MiPaymentWitness -> () -> () -> ()
miPaid_intro _ _ _ = ()

data CompactionCompositeRefusal
  = GitGcTheater
  | DeleteOldCommitsTheater
  | SemanticSquashWithoutComposite
  | SecondArgmin
  | MiUnpaid
  deriving (Eq, Show)

data CompactionCompositeResult
  = CompactionAdmitted Bool
  | CompactionRefused CompactionCompositeRefusal
  deriving (Eq, Show)

{-@ data CompositeCompactionAttempt = CompositeCompactionAttempt
      { compDeleteOldCommits :: Bool, compMi :: MiPaymentWitness
      , compWitness :: Maybe DerivationChainWitness, compProvenanceIntact :: Bool } @-}
data CompositeCompactionAttempt = CompositeCompactionAttempt
  { compDeleteOldCommits :: Bool
  , compMi :: MiPaymentWitness
  , compWitness :: Maybe DerivationChainWitness
  , compProvenanceIntact :: Bool
  }
  deriving (Eq, Show)

{-@ reflect evaluateCompactionAttempt @-}
evaluateCompactionAttempt :: CompositeCompactionAttempt -> CompactionCompositeResult
evaluateCompactionAttempt a =
  if compDeleteOldCommits a then CompactionRefused DeleteOldCommitsTheater
  else if not (miPaidBool (compMi a)) then CompactionRefused MiUnpaid
  else case compWitness a of
    Nothing -> CompactionRefused SemanticSquashWithoutComposite
    Just w ->
      if retainsChainBool w then
        if compProvenanceIntact a then CompactionAdmitted True
        else CompactionRefused SemanticSquashWithoutComposite
      else CompactionRefused SemanticSquashWithoutComposite

{-@ gateCompactionMiRefuseDelete :: a:{CompositeCompactionAttempt | compDeleteOldCommits a}
      -> { evaluateCompactionAttempt a == CompactionRefused DeleteOldCommitsTheater } @-}
gateCompactionMiRefuseDelete :: CompositeCompactionAttempt -> ()
gateCompactionMiRefuseDelete _ = ()
