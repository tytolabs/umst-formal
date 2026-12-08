-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --safe #-}

module UrgeReplicaCoalgebra where

open import Data.Nat using (ℕ)
open import Data.List using (List; []; _∷_)
open import Data.Product using (∃; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)

data ReplicaClass : Set where
  node0 : ReplicaClass
  node1 : ReplicaClass
  forge : ReplicaClass
  luks  : ReplicaClass

data ReplicaTag : Set where
  tagNode0 : ReplicaTag
  tagNode1 : ReplicaTag
  tagForge : ReplicaTag
  tagLuks  : ReplicaTag

replicaClassTag : ReplicaClass → ReplicaTag
replicaClassTag node0 = tagNode0
replicaClassTag node1 = tagNode1
replicaClassTag forge = tagForge
replicaClassTag luks  = tagLuks

replicaClassTag_node0_ne_node1 : replicaClassTag node0 ≢ replicaClassTag node1
replicaClassTag_node0_ne_node1 ()

replicaClassTag_node0_ne_forge : replicaClassTag node0 ≢ replicaClassTag forge
replicaClassTag_node0_ne_forge ()

replicaClassTag_node0_ne_luks : replicaClassTag node0 ≢ replicaClassTag luks
replicaClassTag_node0_ne_luks ()

replicaClassTag_node1_ne_forge : replicaClassTag node1 ≢ replicaClassTag forge
replicaClassTag_node1_ne_forge ()

replicaClassTag_node1_ne_luks : replicaClassTag node1 ≢ replicaClassTag luks
replicaClassTag_node1_ne_luks ()

replicaClassTag_forge_ne_luks : replicaClassTag forge ≢ replicaClassTag luks
replicaClassTag_forge_ne_luks ()

replicaClassesNotXor : Set
replicaClassesNotXor =
  (replicaClassTag node0 ≢ replicaClassTag node1)
  × (replicaClassTag node0 ≢ replicaClassTag forge)
  × (replicaClassTag node0 ≢ replicaClassTag luks)
  × (replicaClassTag node1 ≢ replicaClassTag forge)
  × (replicaClassTag node1 ≢ replicaClassTag luks)
  × (replicaClassTag forge ≢ replicaClassTag luks)

replicaClassesNotXorHolds : replicaClassesNotXor
replicaClassesNotXorHolds =
  replicaClassTag_node0_ne_node1 ,
  replicaClassTag_node0_ne_forge ,
  replicaClassTag_node0_ne_luks ,
  replicaClassTag_node1_ne_forge ,
  replicaClassTag_node1_ne_luks ,
  replicaClassTag_forge_ne_luks

record ReplicaMeshSheaf : Set where
  constructor mkReplicaMeshSheaf
  field
    sectionProbe : ReplicaClass → ℕ

node0SampleSection : ReplicaMeshSheaf → ℕ
node0SampleSection R = ReplicaMeshSheaf.sectionProbe R node0

node1SampleSection : ReplicaMeshSheaf → ℕ
node1SampleSection R = ReplicaMeshSheaf.sectionProbe R node1

forgeSampleSection : ReplicaMeshSheaf → ℕ
forgeSampleSection R = ReplicaMeshSheaf.sectionProbe R forge

luksSampleSection : ReplicaMeshSheaf → ℕ
luksSampleSection R = ReplicaMeshSheaf.sectionProbe R luks

sampleSectionAt : ReplicaClass → ReplicaMeshSheaf → ℕ
sampleSectionAt c R = ReplicaMeshSheaf.sectionProbe R c

record ReplicaSectionBundle : Set where
  constructor mkReplicaSectionBundle
  field
    sec-node0 : ℕ
    sec-node1 : ℕ
    sec-forge : ℕ
    sec-luks  : ℕ

replicaCoalgebraObserve : ReplicaMeshSheaf → ReplicaSectionBundle
replicaCoalgebraObserve R =
  mkReplicaSectionBundle
    (node0SampleSection R)
    (node1SampleSection R)
    (forgeSampleSection R)
    (luksSampleSection R)

replicaCoalgebraObserve_components :
  (R : ReplicaMeshSheaf)
  → (ReplicaSectionBundle.sec-node0 (replicaCoalgebraObserve R) ≡ node0SampleSection R)
  × (ReplicaSectionBundle.sec-node1 (replicaCoalgebraObserve R) ≡ node1SampleSection R)
  × (ReplicaSectionBundle.sec-forge (replicaCoalgebraObserve R) ≡ forgeSampleSection R)
  × (ReplicaSectionBundle.sec-luks  (replicaCoalgebraObserve R) ≡ luksSampleSection R)
replicaCoalgebraObserve_components _ = refl , refl , refl , refl

sampleSectionAt_node0 : (R : ReplicaMeshSheaf) → sampleSectionAt node0 R ≡ node0SampleSection R
sampleSectionAt_node0 _ = refl

sampleSectionAt_node1 : (R : ReplicaMeshSheaf) → sampleSectionAt node1 R ≡ node1SampleSection R
sampleSectionAt_node1 _ = refl

sampleSectionAt_forge : (R : ReplicaMeshSheaf) → sampleSectionAt forge R ≡ forgeSampleSection R
sampleSectionAt_forge _ = refl

sampleSectionAt_luks : (R : ReplicaMeshSheaf) → sampleSectionAt luks R ≡ luksSampleSection R
sampleSectionAt_luks _ = refl

witnessReplicaSheaf : ReplicaMeshSheaf
witnessReplicaSheaf = mkReplicaMeshSheaf λ
  { node0 → 1
  ; node1 → 2
  ; forge → 3
  ; luks  → 4
  }

node0DoesNotCloseLuks : ∃ λ R → node0SampleSection R ≢ luksSampleSection R
node0DoesNotCloseLuks = witnessReplicaSheaf , (λ ())

data EgressEndpoint : Set where
  tailscaleAdmin : EgressEndpoint

networkEgress : ReplicaClass → List EgressEndpoint
networkEgress luks = []
networkEgress _    = tailscaleAdmin ∷ []

luks_network_egress_empty : networkEgress luks ≡ []
luks_network_egress_empty = refl

node0_network_egress_tailscale : networkEgress node0 ≡ (tailscaleAdmin ∷ [])
node0_network_egress_tailscale = refl

record ReplicaHistoryMove : Set₁ where
  constructor mkReplicaHistoryMove
  field
    gateChecked  : Set
    mergeSafe    : Set
    provenanceOk : Set

admissibleReplicaCoalgebra : ReplicaHistoryMove → Set
admissibleReplicaCoalgebra h =
  ReplicaHistoryMove.gateChecked h
  × ReplicaHistoryMove.mergeSafe h
  × ReplicaHistoryMove.provenanceOk h

admissibleReplicaCoalgebra_intro :
  (h : ReplicaHistoryMove)
  → ReplicaHistoryMove.gateChecked h
  → ReplicaHistoryMove.mergeSafe h
  → ReplicaHistoryMove.provenanceOk h
  → admissibleReplicaCoalgebra h
admissibleReplicaCoalgebra_intro _ hg hm hp = hg , hm , hp
