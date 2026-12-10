(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)

(* ===================================================================== *)
(*  UMST-Formal: UrgeOverlayAdmit.v                                       *)
(*                                                                        *)
(*  Constructive Coq twin of Lean/Urge/OverlayAdmit.lean (all 13 items). *)
(* ===================================================================== *)

Record OverlayCarrier := mkOverlayCarrier {
  oc_packetArrived      : Prop;
  oc_suiteBound         : Prop;
  oc_gateAdmit          : Prop;
  oc_occupancyCanonical : Prop;
}.

(* Predicate 1: overlayAdmissible *)
Definition overlayAdmissible (c : OverlayCarrier) : Prop :=
  oc_suiteBound c /\ oc_gateAdmit c /\ oc_occupancyCanonical c.

Definition tunnelOnly : OverlayCarrier :=
  mkOverlayCarrier True False False False.

Theorem packet_arrival_not_sufficient (c : OverlayCarrier) (hs : ~ oc_suiteBound c) :
  ~ overlayAdmissible c.
Proof. intros [H1 _]. exact (hs H1). Qed.

Theorem tunnel_only_inadmissible : ~ overlayAdmissible tunnelOnly.
Proof. apply packet_arrival_not_sufficient. intro H. exact H. Qed.

Record ReplicaLag := mkReplicaLag {
  rl_magicDnsName          : Prop;
  rl_occupancyRemainderSdf : Prop;
}.

(* Predicate 2: lagIdentifiedGeometrically *)
Definition lagIdentifiedGeometrically (r : ReplicaLag) : Prop :=
  rl_occupancyRemainderSdf r /\ ~ rl_magicDnsName r.

Theorem magicdns_not_geometric (r : ReplicaLag)
    (_hm : rl_magicDnsName r) (hn : ~ rl_occupancyRemainderSdf r) :
  ~ lagIdentifiedGeometrically r.
Proof. intros [H1 _]. exact (hn H1). Qed.

Theorem gate_missing_not_admissible (c : OverlayCarrier) (hg : ~ oc_gateAdmit c) :
  ~ overlayAdmissible c.
Proof. intros [_ [H2 _]]. exact (hg H2). Qed.

Theorem occupancy_missing_not_admissible (c : OverlayCarrier) (ho : ~ oc_occupancyCanonical c) :
  ~ overlayAdmissible c.
Proof. intros [_ [_ H3]]. exact (ho H3). Qed.

Inductive OverlayAdminPlane : Type :=
  | OAP_Lan
  | OAP_WireGuard
  | OAP_TailscaleFallback.

(* Predicate 3: productionAdminPlaneAdmissible *)
Definition productionAdminPlaneAdmissible (p : OverlayAdminPlane) : Prop :=
  match p with
  | OAP_Lan               => True
  | OAP_WireGuard         => True
  | OAP_TailscaleFallback => False
  end.

Record DidBoundWgPeer := mkDidBoundWgPeer {
  wg_plane         : OverlayAdminPlane;
  wg_cgnatEndpoint : Prop;
  wg_kernelApply   : Prop;
}.

(* Predicate 4: didBoundWgAdmissible *)
Definition didBoundWgAdmissible (p : DidBoundWgPeer) : Prop :=
  productionAdminPlaneAdmissible (wg_plane p) /\ ~ wg_cgnatEndpoint p /\ ~ wg_kernelApply p.

Theorem tailscale_wg_peer_refused :
  ~ didBoundWgAdmissible (mkDidBoundWgPeer OAP_TailscaleFallback False False).
Proof. intros [H1 _]. exact H1. Qed.

Theorem cgnat_wg_peer_refused :
  ~ didBoundWgAdmissible (mkDidBoundWgPeer OAP_WireGuard True False).
Proof. intros [_ [H2 _]]. exact (H2 I). Qed.

Theorem kernel_apply_wg_peer_refused :
  ~ didBoundWgAdmissible (mkDidBoundWgPeer OAP_WireGuard False True).
Proof. intros [_ [_ H3]]. exact (H3 I). Qed.

Theorem lan_wg_peer_eligible :
  didBoundWgAdmissible (mkDidBoundWgPeer OAP_Lan False False).
Proof. split; [exact I | split; intro H; exact H]. Qed.
