-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --safe #-}

-- | Constructive Agda twin of Lean/Urge/OverlayAdmit.lean (all 13 items).
module UrgeOverlayAdmit where

open import Data.Empty using (⊥)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)

¬_ : Set → Set
¬ A = A → ⊥

record OverlayCarrier : Set₁ where
  constructor mkOC
  field
    packetArrived      : Set
    suiteBound         : Set
    gateAdmit          : Set
    occupancyCanonical : Set

-- Predicate 1: overlayAdmissible
overlayAdmissible : OverlayCarrier → Set
overlayAdmissible c =
  OverlayCarrier.suiteBound c ×
  (OverlayCarrier.gateAdmit c × OverlayCarrier.occupancyCanonical c)

tunnelOnly : OverlayCarrier
tunnelOnly = mkOC ⊤ ⊥ ⊥ ⊥

packet-arrival-not-sufficient : ∀ {c : OverlayCarrier} → ¬ OverlayCarrier.suiteBound c → ¬ overlayAdmissible c
packet-arrival-not-sufficient hs h = hs (proj₁ h)

tunnel-only-inadmissible : ¬ overlayAdmissible tunnelOnly
tunnel-only-inadmissible = packet-arrival-not-sufficient {tunnelOnly} (λ h → h)

record ReplicaLag : Set₁ where
  constructor mkRL
  field
    magicDnsName          : Set
    occupancyRemainderSdf : Set

-- Predicate 2: lagIdentifiedGeometrically
lagIdentifiedGeometrically : ReplicaLag → Set
lagIdentifiedGeometrically r =
  ReplicaLag.occupancyRemainderSdf r × (¬ ReplicaLag.magicDnsName r)

magicdns-not-geometric : ∀ {r : ReplicaLag} →
  ReplicaLag.magicDnsName r → ¬ ReplicaLag.occupancyRemainderSdf r → ¬ lagIdentifiedGeometrically r
magicdns-not-geometric _ hn h = hn (proj₁ h)

gate-missing-not-admissible : ∀ {c : OverlayCarrier} → ¬ OverlayCarrier.gateAdmit c → ¬ overlayAdmissible c
gate-missing-not-admissible hg h = hg (proj₁ (proj₂ h))

occupancy-missing-not-admissible : ∀ {c : OverlayCarrier} → ¬ OverlayCarrier.occupancyCanonical c → ¬ overlayAdmissible c
occupancy-missing-not-admissible ho h = ho (proj₂ (proj₂ h))

data OverlayAdminPlane : Set where
  lan               : OverlayAdminPlane
  wireGuard         : OverlayAdminPlane
  tailscaleFallback : OverlayAdminPlane

-- Predicate 3: productionAdminPlaneAdmissible
productionAdminPlaneAdmissible : OverlayAdminPlane → Set
productionAdminPlaneAdmissible lan               = ⊤
productionAdminPlaneAdmissible wireGuard         = ⊤
productionAdminPlaneAdmissible tailscaleFallback = ⊥

record DidBoundWgPeer : Set₁ where
  constructor mkWG
  field
    plane         : OverlayAdminPlane
    cgnatEndpoint : Set
    kernelApply   : Set

-- Predicate 4: didBoundWgAdmissible
didBoundWgAdmissible : DidBoundWgPeer → Set
didBoundWgAdmissible p =
  productionAdminPlaneAdmissible (DidBoundWgPeer.plane p) ×
  ((¬ DidBoundWgPeer.cgnatEndpoint p) × (¬ DidBoundWgPeer.kernelApply p))

tailscale-wg-peer-refused : ¬ didBoundWgAdmissible (mkWG tailscaleFallback ⊥ ⊥)
tailscale-wg-peer-refused h = proj₁ h

cgnat-wg-peer-refused : ¬ didBoundWgAdmissible (mkWG wireGuard ⊤ ⊥)
cgnat-wg-peer-refused h = proj₁ (proj₂ h) tt

kernel-apply-wg-peer-refused : ¬ didBoundWgAdmissible (mkWG wireGuard ⊥ ⊤)
kernel-apply-wg-peer-refused h = proj₂ (proj₂ h) tt

lan-wg-peer-eligible : didBoundWgAdmissible (mkWG lan ⊥ ⊥)
lan-wg-peer-eligible = tt , ((λ h → h) , (λ h → h))
