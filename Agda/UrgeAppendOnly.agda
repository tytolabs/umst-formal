-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- Twin of Lean/Urge/AppendOnly.lean: the append-only discipline of history: an admitted transition moves the head to a
-- strictly later commit id, a silent rewrite is a move to an earlier or the same one, and a recovery that strictly
-- extends its prior snapshot is no silent rewrite. Over the history records of Agda/UrgeAdmitKleisli.agda; no
-- postulate.

module UrgeAppendOnly where

open import Data.List using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Nat using (_<_; _≤_)
open import Data.Nat.Properties using (<⇒≱)
open import Data.Product using (_×_)
open import Relation.Nullary using (¬_)

open import UrgeAdmitKleisli using (HistorySnapshot; HistoryTransition; AdmissibleHistoryTransition)
open HistorySnapshot using (commitId)
open HistoryTransition using (prior; post)

appendOnlyCommitMove : HistoryTransition → Set
appendOnlyCommitMove t = commitId (prior t) < commitId (post t)

appendOnlyInvariant : HistoryTransition → Set
appendOnlyInvariant t = appendOnlyCommitMove t

silentRewrite : HistoryTransition → Set
silentRewrite t = commitId (post t) ≤ commitId (prior t)

appendOnlyAdmittedTransition : HistoryTransition → Set
appendOnlyAdmittedTransition t = AdmissibleHistoryTransition t × appendOnlyInvariant t

appendOnlyHistoryChain : List HistoryTransition → Set
appendOnlyHistoryChain ts = ∀ {t} → t ∈ ts → appendOnlyCommitMove t

recoveryAppendOnly : HistorySnapshot → HistorySnapshot → Set
recoveryAppendOnly p q = commitId p < commitId q

silentRewriteSnapshots : HistorySnapshot → HistorySnapshot → Set
silentRewriteSnapshots p q = commitId q ≤ commitId p

recoveryAppendOnly-refusesSilentRewrite : ∀ p q → recoveryAppendOnly p q → ¬ silentRewriteSnapshots p q
recoveryAppendOnly-refusesSilentRewrite p q h = <⇒≱ h

selfHealAppendOnly : HistoryTransition → Set
selfHealAppendOnly t = recoveryAppendOnly (prior t) (post t)
