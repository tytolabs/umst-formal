-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --safe #-}

module UrgeNoWorkLost where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Nat using (ℕ; _≟_)
open import Data.List using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product using (∃; _,_; _×_)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Relation.Nullary using (¬_; Dec; yes; no)

-- ================================================================
-- SECTION 1: Admitted change + replica reachability carriers
-- ================================================================

record AdmittedChange : Set where
  constructor mkAdmittedChange
  field
    changeId  : ℕ
    contentId : ℕ
    commitId  : ℕ

record ReplicaReachability : Set where
  constructor mkReplicaReachability
  field
    replicaId    : ℕ
    reachableIds : List ℕ

reachableFromSomeReplica : AdmittedChange → List ReplicaReachability → Set
reachableFromSomeReplica c replicas =
  ∃ λ r → (r ∈ replicas) × (AdmittedChange.changeId c ∈ ReplicaReachability.reachableIds r)

data UrgeOperationKind : Set where
  opSync       : UrgeOperationKind
  opReconcile  : UrgeOperationKind
  opTransport  : UrgeOperationKind
  opRefuseHold : UrgeOperationKind

record UrgeOperation : Set where
  constructor mkUrgeOperation
  field
    kind                  : UrgeOperationKind
    preservesReachability : Bool

applyOperation : List ReplicaReachability → UrgeOperation → List ReplicaReachability
applyOperation replicas op =
  if UrgeOperation.preservesReachability op then replicas
  else map (λ r → mkReplicaReachability (ReplicaReachability.replicaId r) []) replicas

orphansAdmittedChange : AdmittedChange → List ReplicaReachability → Set
orphansAdmittedChange c post = ¬ reachableFromSomeReplica c post

noWorkLost : AdmittedChange → List ReplicaReachability → List ReplicaReachability → UrgeOperation → Set
noWorkLost c pre post _op = reachableFromSomeReplica c pre → reachableFromSomeReplica c post

noWorkLostInvariant : AdmittedChange → List ReplicaReachability → UrgeOperation → Set
noWorkLostInvariant c replicas op = noWorkLost c replicas (applyOperation replicas op) op

-- ================================================================
-- SECTION 2: Positive refuse + preserving-op theorems
-- ================================================================

record OrphanRefusal : Set where
  constructor mkOrphanRefusal
  field
    changeId : ℕ

refuseOrphan : ℕ → OrphanRefusal
refuseOrphan cid = mkOrphanRefusal cid

refuseOrphan_positive : (cid : ℕ) → OrphanRefusal.changeId (refuseOrphan cid) ≡ cid
refuseOrphan_positive _ = refl

preservingOp_identity :
  (replicas : List ReplicaReachability) → (op : UrgeOperation)
  → UrgeOperation.preservesReachability op ≡ true
  → applyOperation replicas op ≡ replicas
preservingOp_identity replicas (mkUrgeOperation _ true) refl = refl

noWorkLost_preservingOp :
  (c : AdmittedChange) → (replicas : List ReplicaReachability) → (op : UrgeOperation)
  → UrgeOperation.preservesReachability op ≡ true
  → reachableFromSomeReplica c replicas
  → reachableFromSomeReplica c (applyOperation replicas op)
noWorkLost_preservingOp _ _ (mkUrgeOperation _ true) refl hr = hr

noWorkLostInvariant_preservingOp :
  (c : AdmittedChange) → (replicas : List ReplicaReachability) → (op : UrgeOperation)
  → UrgeOperation.preservesReachability op ≡ true
  → noWorkLostInvariant c replicas op
noWorkLostInvariant_preservingOp c replicas op h hr =
  noWorkLost_preservingOp c replicas op h hr

private
  inNatDec : (x : ℕ) → (xs : List ℕ) → Dec (x ∈ xs)
  inNatDec _ [] = no (λ ())
  inNatDec x (y ∷ ys) with x ≟ y
  ... | yes refl = yes (here refl)
  ... | no x≢y with inNatDec x ys
  ...   | yes x∈ys = yes (there x∈ys)
  ...   | no x∉ys  = no λ { (here refl) → x≢y refl ; (there p) → x∉ys p }

  reachableDec : (c : AdmittedChange) → (rs : List ReplicaReachability)
               → Dec (reachableFromSomeReplica c rs)
  reachableDec _ [] = no λ { (_ , () , _) }
  reachableDec c (r ∷ rs) with inNatDec (AdmittedChange.changeId c) (ReplicaReachability.reachableIds r)
  ... | yes cid∈r = yes (r , here refl , cid∈r)
  ... | no cid∉r with reachableDec c rs
  ...   | yes (r' , r'∈rs , cid∈r') = yes (r' , there r'∈rs , cid∈r')
  ...   | no ¬rec = no λ { (_ , here refl , p) → cid∉r p ; (r' , there q , p) → ¬rec (r' , q , p) }

noWorkLost_iff_not_orphan :
  (c : AdmittedChange) → (pre post : List ReplicaReachability) → (op : UrgeOperation)
  → (noWorkLost c pre post op → (reachableFromSomeReplica c pre → ¬ orphansAdmittedChange c post))
  × ((reachableFromSomeReplica c pre → ¬ orphansAdmittedChange c post) → noWorkLost c pre post op)
noWorkLost_iff_not_orphan c pre post _ =
  (λ h hpre hnot → hnot (h hpre))
  , (λ h hpre → helper (reachableDec c post) (h hpre))
  where
    helper : Dec (reachableFromSomeReplica c post)
           → ¬ ¬ reachableFromSomeReplica c post
           → reachableFromSomeReplica c post
    helper (yes p) _  = p
    helper (no ¬p) dn = ⊥-elim (dn ¬p)

-- ================================================================
-- SECTION 3: Fixtures + catalog witnesses
-- ================================================================

fixtureChange : AdmittedChange
fixtureChange = mkAdmittedChange 101 5381 7

fixtureReplicaA : ReplicaReachability
fixtureReplicaA = mkReplicaReachability 1 (101 ∷ 102 ∷ [])

fixtureReplicaB : ReplicaReachability
fixtureReplicaB = mkReplicaReachability 2 (202 ∷ [])

fixtureCatalog : List ReplicaReachability
fixtureCatalog = fixtureReplicaA ∷ fixtureReplicaB ∷ []

fixturePreservingOp : UrgeOperation
fixturePreservingOp = mkUrgeOperation opSync true

fixtureOrphaningOp : UrgeOperation
fixtureOrphaningOp = mkUrgeOperation opReconcile false

fixture_reachable : reachableFromSomeReplica fixtureChange fixtureCatalog
fixture_reachable = fixtureReplicaA , here refl , here refl

fixture_noWorkLost_preserving :
  noWorkLostInvariant fixtureChange fixtureCatalog fixturePreservingOp
fixture_noWorkLost_preserving =
  noWorkLostInvariant_preservingOp fixtureChange fixtureCatalog fixturePreservingOp refl

fixture_orphaning_clears_catalog :
  applyOperation fixtureCatalog fixtureOrphaningOp
    ≡ (mkReplicaReachability 1 [] ∷ mkReplicaReachability 2 [] ∷ [])
fixture_orphaning_clears_catalog = refl

fixture_orphan_after_bad_op :
  orphansAdmittedChange fixtureChange (applyOperation fixtureCatalog fixtureOrphaningOp)
fixture_orphan_after_bad_op (_ , here refl , ())
fixture_orphan_after_bad_op (_ , there (here refl) , ())
fixture_orphan_after_bad_op (_ , there (there ()) , _)
