-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- Twin of Lean/Urge/ExcitementImport.lean, Coq/UrgeExcitementImport.v and Agda/UrgeExcitementImport.agda: Urge
-- history recovery is the selection of UMST.Excitement, with no second argmin; recovery and its bare form agree with
-- select, an empty successor list gives the residue NoCandidates, and a recovered successor is an admissible step from
-- the prior head. Selection is read in its one-parameter form selectSel (Selected or Refused, the Sum of Lean), whose
-- reflection LiquidHaskell sorts soundly; UMST.Excitement.select is the same result as an Either. Each theorem is a LiquidHaskell proof (checked when the cabal library liquid-twins builds). A Lean,
-- Coq or Agda candidate carries the admissibility of its move; the Haskell candidate carries none, so the
-- admissibility theorem takes the admissibility relation and the admission of every successor (allAdm) as arguments.
module UMST.UrgeExcitementImport
  ( HistoryRecoveryCtx (..)
  , urgeRecovery
  , urgeRecoverySelect
  , allAdm
  , admittedAcc
  , excitementImportProductionWired
  , urgeRecovery_eq_select
  , urgeRecoverySelect_eq_select
  , urgeRecovery_eq_urgeRecoverySelect
  , urgeRecovery_empty
  , urgeRecovery_admissible
  ) where

import UMST.Excitement

-- | The context of a history recovery: the prior head and its successor candidates.
{-@ data HistoryRecoveryCtx s = HistoryRecoveryCtx {prior :: s, successors :: [Cand s]} @-}
data HistoryRecoveryCtx s = HistoryRecoveryCtx {prior :: s, successors :: [Cand s]}

{-@ reflect urgeRecovery @-}
urgeRecovery :: (s -> Rational) -> HistoryRecoveryCtx s -> Selection s
urgeRecovery energy ctx = selectSel energy (prior ctx) (successors ctx)

{-@ reflect urgeRecoverySelect @-}
urgeRecoverySelect :: (s -> Rational) -> s -> [Cand s] -> Selection s
urgeRecoverySelect energy p succs = selectSel energy p succs

-- | Every candidate's move from @src@ is admitted by @adm@.
{-@ reflect allAdm @-}
allAdm :: (s -> s -> Bool) -> s -> [Cand s] -> Bool
allAdm _ _ [] = True
allAdm adm src (c : cs) = adm src (tgt c) && allAdm adm src cs

-- | An accumulator of the argmin fold holds no candidate or an admitted one.
{-@ reflect admittedAcc @-}
admittedAcc :: (s -> s -> Bool) -> s -> Maybe (Cand s) -> Bool
admittedAcc _ _ Nothing = True
admittedAcc adm src (Just a) = adm src (tgt a)

excitementImportProductionWired :: Bool
excitementImportProductionWired = False

{-@ urgeRecovery_eq_select
      :: f:(s -> Rational) -> ctx:HistoryRecoveryCtx s -> { urgeRecovery f ctx == selectSel f (prior ctx) (successors ctx) } @-}
urgeRecovery_eq_select :: (s -> Rational) -> HistoryRecoveryCtx s -> ()
urgeRecovery_eq_select _ _ = ()

{-@ urgeRecoverySelect_eq_select
      :: f:(s -> Rational) -> p:s -> succs:[Cand s] -> { urgeRecoverySelect f p succs == selectSel f p succs } @-}
urgeRecoverySelect_eq_select :: (s -> Rational) -> s -> [Cand s] -> ()
urgeRecoverySelect_eq_select _ _ _ = ()

{-@ urgeRecovery_eq_urgeRecoverySelect
      :: f:(s -> Rational) -> ctx:HistoryRecoveryCtx s
      -> { urgeRecovery f ctx == urgeRecoverySelect f (prior ctx) (successors ctx) } @-}
urgeRecovery_eq_urgeRecoverySelect :: (s -> Rational) -> HistoryRecoveryCtx s -> ()
urgeRecovery_eq_urgeRecoverySelect _ _ = ()

{-@ urgeRecovery_empty :: f:(s -> Rational) -> p:s -> { urgeRecoverySelect f p [] == Refused NoCandidates } @-}
urgeRecovery_empty :: (s -> Rational) -> s -> ()
urgeRecovery_empty _ _ = ()

-- | The tagged candidates of admitted candidates are admitted.
{-@ taggedAdmitted
      :: adm:(s -> s -> Bool) -> src:s -> cs:[Cand s] -> {_:() | allAdm adm src cs} -> { allAdm adm src (taggedOf cs) } @-}
taggedAdmitted :: (s -> s -> Bool) -> s -> [Cand s] -> () -> ()
taggedAdmitted _ _ [] _ = ()
taggedAdmitted adm src (c : cs) _ =
  if evidenceTagged c then taggedAdmitted adm src cs () else taggedAdmitted adm src cs ()

-- | One argmin step keeps the accumulator admitted.
{-@ pickAdmitted
      :: f:(s -> Rational) -> adm:(s -> s -> Bool) -> src:s -> acc:Maybe (Cand s) -> c:Cand s
      -> {_:() | admittedAcc adm src acc && adm src (tgt c)} -> { admittedAcc adm src (pickMin f acc c) } @-}
pickAdmitted :: (s -> Rational) -> (s -> s -> Bool) -> s -> Maybe (Cand s) -> Cand s -> () -> ()
pickAdmitted _ _ _ Nothing _ _ = ()
pickAdmitted f _ _ (Just b) c _ =
  if candEnergy f c < candEnergy f b
    then ()
    else if candEnergy f b < candEnergy f c then () else if cid c < cid b then () else ()

-- | The argmin fold over admitted candidates from an admitted accumulator ends admitted.
{-@ foldAdmitted
      :: f:(s -> Rational) -> adm:(s -> s -> Bool) -> src:s -> acc:Maybe (Cand s) -> cs:[Cand s]
      -> {_:() | admittedAcc adm src acc && allAdm adm src cs} -> { admittedAcc adm src (foldPick f acc cs) } @-}
foldAdmitted :: (s -> Rational) -> (s -> s -> Bool) -> s -> Maybe (Cand s) -> [Cand s] -> () -> ()
foldAdmitted _ _ _ _ [] _ = ()
foldAdmitted f adm src acc (c : cs) _ = pickAdmitted f adm src acc c () `seq` foldAdmitted f adm src (pickMin f acc c) cs ()

{-@ urgeRecovery_admissible
      :: f:(s -> Rational) -> adm:(s -> s -> Bool) -> p:s -> succs:[Cand s] -> c:Cand s
      -> {_:() | allAdm adm p succs} -> {_:() | urgeRecoverySelect f p succs == Selected c} -> { adm p (tgt c) } @-}
urgeRecovery_admissible :: (s -> Rational) -> (s -> s -> Bool) -> s -> [Cand s] -> Cand s -> () -> () -> ()
urgeRecovery_admissible _ _ _ [] _ _ _ = ()
urgeRecovery_admissible f adm p succs@(_ : _) _ _ _ = case taggedOf succs of
  [] -> ()
  tagged@(_ : _) -> case foldPick f Nothing tagged of
    Nothing -> ()
    Just c' ->
      if candEnergy f c' < f p
        then taggedAdmitted adm p succs () `seq` foldAdmitted f adm p Nothing tagged () `seq` admittedChoice adm p c'
        else ()

-- | An admitted accumulator holding @c@ admits @c@.
{-@ admittedChoice :: adm:(s -> s -> Bool) -> p:s -> c:Cand s -> { admittedAcc adm p (Just c) <=> adm p (tgt c) } @-}
admittedChoice :: (s -> s -> Bool) -> s -> Cand s -> ()
admittedChoice _ _ _ = ()
