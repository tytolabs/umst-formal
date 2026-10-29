-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# LANGUAGE CPP #-}
{-# LANGUAGE PackageImports #-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- Twin of Lean/Urge/AppendOnly.lean, Coq/UrgeAppendOnly.v and Agda/UrgeAppendOnly.agda: the append-only discipline of
-- history: an admitted transition moves the head to a strictly later commit id, a silent rewrite is a move to an
-- earlier or the same one, and a recovery that strictly extends its prior snapshot is no silent rewrite. The
-- definitions (Props in Lean, Coq and Agda) are their decided values; the theorem is a LiquidHaskell proof (checked
-- when the cabal library liquid-twins builds) over the snapshots' commit ids.
module UMST.UrgeAppendOnly
  ( snapshotCommitId
  , appendOnlyCommitMove
  , appendOnlyInvariant
  , silentRewrite
  , appendOnlyAdmittedTransition
  , appendOnlyHistoryChain
  , recoveryAppendOnly
  , silentRewriteSnapshots
  , selfHealAppendOnly
  , recoveryAppendOnly_refusesSilentRewrite
  ) where

#ifdef LIQUID_TWINS
import "umst-formal" UMST.UrgeAdmitKleisli (HistorySnapshot (..), HistoryTransition, admissibleHistoryTransition, postSnapshot, priorSnapshot)
#else
import UMST.UrgeAdmitKleisli (HistorySnapshot (..), HistoryTransition, admissibleHistoryTransition, postSnapshot, priorSnapshot)
#endif

-- | The commit id of a snapshot, read by pattern so the refinement logic sees it.
{-@ reflect snapshotCommitId @-}
snapshotCommitId :: HistorySnapshot -> Int
snapshotCommitId (HistorySnapshot c _) = c

appendOnlyCommitMove :: HistoryTransition -> Bool
appendOnlyCommitMove t = snapshotCommitId (priorSnapshot t) < snapshotCommitId (postSnapshot t)

appendOnlyInvariant :: HistoryTransition -> Bool
appendOnlyInvariant t = appendOnlyCommitMove t

silentRewrite :: HistoryTransition -> Bool
silentRewrite t = snapshotCommitId (postSnapshot t) <= snapshotCommitId (priorSnapshot t)

appendOnlyAdmittedTransition :: HistoryTransition -> Bool
appendOnlyAdmittedTransition t = admissibleHistoryTransition t && appendOnlyInvariant t

appendOnlyHistoryChain :: [HistoryTransition] -> Bool
appendOnlyHistoryChain ts = all appendOnlyCommitMove ts

{-@ reflect recoveryAppendOnly @-}
recoveryAppendOnly :: HistorySnapshot -> HistorySnapshot -> Bool
recoveryAppendOnly p q = snapshotCommitId p < snapshotCommitId q

{-@ reflect silentRewriteSnapshots @-}
silentRewriteSnapshots :: HistorySnapshot -> HistorySnapshot -> Bool
silentRewriteSnapshots p q = snapshotCommitId q <= snapshotCommitId p

{-@ recoveryAppendOnly_refusesSilentRewrite
      :: p:HistorySnapshot -> q:HistorySnapshot -> {_:() | recoveryAppendOnly p q} -> { not (silentRewriteSnapshots p q) } @-}
recoveryAppendOnly_refusesSilentRewrite :: HistorySnapshot -> HistorySnapshot -> () -> ()
recoveryAppendOnly_refusesSilentRewrite _ _ _ = ()

selfHealAppendOnly :: HistoryTransition -> Bool
selfHealAppendOnly t = recoveryAppendOnly (priorSnapshot t) (postSnapshot t)
