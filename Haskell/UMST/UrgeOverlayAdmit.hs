-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}
-- |
-- LiquidHaskell twin of all 13 declarations of @Lean/Urge/OverlayAdmit.lean@
-- (4 predicates + 9 theorems).
module UMST.UrgeOverlayAdmit
  ( OverlayAdminPlane (..)
  , overlayAdmissible
  , lagIdentifiedGeometrically
  , productionAdminPlaneAdmissible
  , didBoundWgAdmissible
  , packetArrivalNotSufficient
  , tunnelOnlyInadmissible
  , magicdnsNotGeometric
  , gateMissingNotAdmissible
  , occupancyMissingNotAdmissible
  , tailscaleWgPeerRefused
  , cgnatWgPeerRefused
  , kernelApplyWgPeerRefused
  , lanWgPeerEligible
  ) where

data OverlayAdminPlane = OapLan | OapWireGuard | OapTailscaleFallback
  deriving (Eq)

-- | Predicate 1: Twin of @overlayAdmissible@.
{-@ inline overlayAdmissible @-}
{-@ overlayAdmissible :: suiteBound:{Bool | suiteBound == suiteBound} -> gateAdmit:Bool -> occupancyCanonical:Bool -> Bool @-}
overlayAdmissible :: Bool -> Bool -> Bool -> Bool
overlayAdmissible suiteBound gateAdmit occupancyCanonical =
  suiteBound && gateAdmit && occupancyCanonical

-- | Predicate 2: Twin of @lagIdentifiedGeometrically@.
{-@ inline lagIdentifiedGeometrically @-}
{-@ lagIdentifiedGeometrically :: occRemSdf:{Bool | occRemSdf == occRemSdf} -> magicDns:Bool -> Bool @-}
lagIdentifiedGeometrically :: Bool -> Bool -> Bool
lagIdentifiedGeometrically occRemSdf magicDns = occRemSdf && not magicDns

-- | Predicate 3: Twin of @productionAdminPlaneAdmissible@.
{-@ reflect productionAdminPlaneAdmissible @-}
{-@ productionAdminPlaneAdmissible :: p:{OverlayAdminPlane | p == p} -> Bool @-}
productionAdminPlaneAdmissible :: OverlayAdminPlane -> Bool
productionAdminPlaneAdmissible OapLan               = True
productionAdminPlaneAdmissible OapWireGuard         = True
productionAdminPlaneAdmissible OapTailscaleFallback = False

-- | Predicate 4: Twin of @didBoundWgAdmissible@.
{-@ inline didBoundWgAdmissible @-}
{-@ didBoundWgAdmissible :: plane:{OverlayAdminPlane | plane == plane} -> cgnat:Bool -> kernelApply:Bool -> Bool @-}
didBoundWgAdmissible :: OverlayAdminPlane -> Bool -> Bool -> Bool
didBoundWgAdmissible plane cgnat kernelApply =
  productionAdminPlaneAdmissible plane && not cgnat && not kernelApply

-- | 1. Twin of @packet_arrival_not_sufficient@.
{-@ packetArrivalNotSufficient
      :: suiteBound:{Bool | not suiteBound} -> gateAdmit:Bool -> occ:Bool
      -> { not (overlayAdmissible suiteBound gateAdmit occ) }
@-}
packetArrivalNotSufficient :: Bool -> Bool -> Bool -> ()
packetArrivalNotSufficient _ _ _ = ()

-- | 2. Twin of @tunnel_only_inadmissible@.
{-@ tunnelOnlyInadmissible :: { not (overlayAdmissible False False False) } @-}
tunnelOnlyInadmissible :: ()
tunnelOnlyInadmissible = ()

-- | 3. Twin of @magicdns_not_geometric@.
{-@ magicdnsNotGeometric
      :: magicDns:{Bool | magicDns} -> occRemSdf:{Bool | not occRemSdf}
      -> { not (lagIdentifiedGeometrically occRemSdf magicDns) }
@-}
magicdnsNotGeometric :: Bool -> Bool -> ()
magicdnsNotGeometric _ _ = ()

-- | 4. Twin of @gate_missing_not_admissible@.
{-@ gateMissingNotAdmissible
      :: suiteBound:Bool -> gateAdmit:{Bool | not gateAdmit} -> occ:Bool
      -> { not (overlayAdmissible suiteBound gateAdmit occ) }
@-}
gateMissingNotAdmissible :: Bool -> Bool -> Bool -> ()
gateMissingNotAdmissible _ _ _ = ()

-- | 5. Twin of @occupancy_missing_not_admissible@.
{-@ occupancyMissingNotAdmissible
      :: suiteBound:Bool -> gateAdmit:Bool -> occ:{Bool | not occ}
      -> { not (overlayAdmissible suiteBound gateAdmit occ) }
@-}
occupancyMissingNotAdmissible :: Bool -> Bool -> Bool -> ()
occupancyMissingNotAdmissible _ _ _ = ()

-- | 6. Twin of @tailscale_wg_peer_refused@.
{-@ tailscaleWgPeerRefused :: { not (didBoundWgAdmissible OapTailscaleFallback False False) } @-}
tailscaleWgPeerRefused :: ()
tailscaleWgPeerRefused = ()

-- | 7. Twin of @cgnat_wg_peer_refused@.
{-@ cgnatWgPeerRefused :: { not (didBoundWgAdmissible OapWireGuard True False) } @-}
cgnatWgPeerRefused :: ()
cgnatWgPeerRefused = ()

-- | 8. Twin of @kernel_apply_wg_peer_refused@.
{-@ kernelApplyWgPeerRefused :: { not (didBoundWgAdmissible OapWireGuard False True) } @-}
kernelApplyWgPeerRefused :: ()
kernelApplyWgPeerRefused = ()

-- | 9. Twin of @lan_wg_peer_eligible@.
{-@ lanWgPeerEligible :: { didBoundWgAdmissible OapLan False False } @-}
lanWgPeerEligible :: ()
lanWgPeerEligible = ()
