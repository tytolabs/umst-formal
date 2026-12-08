(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(**
  UMST-Formal: Coq/UrgeReplicaCoalgebra.v

  Rocq/Coq twin of [Lean/Urge/ReplicaCoalgebra.lean].
  Meso acting Urge — §15.4 admissible replica coalgebra:
  node-0, node-1, forge, and luks are distinct sample sections of one
  mesh sheaf (not XOR worlds), and offline LUKS carries empty network egress.
*)

From Stdlib Require Import String List Arith.
Import ListNotations.
Open Scope string_scope.

Module UMST_Urge_ReplicaCoalgebra.

Inductive ReplicaClass : Type :=
  | RCNode0
  | RCNode1
  | RCForge
  | RCLuks.

Definition replicaClassTag (c : ReplicaClass) : string :=
  match c with
  | RCNode0 => "node-0"
  | RCNode1 => "node-1"
  | RCForge => "forge"
  | RCLuks  => "luks"
  end.

Theorem replicaClassTag_node0_ne_node1 :
  replicaClassTag RCNode0 <> replicaClassTag RCNode1.
Proof. discriminate. Qed.

Theorem replicaClassTag_node0_ne_forge :
  replicaClassTag RCNode0 <> replicaClassTag RCForge.
Proof. discriminate. Qed.

Theorem replicaClassTag_node0_ne_luks :
  replicaClassTag RCNode0 <> replicaClassTag RCLuks.
Proof. discriminate. Qed.

Theorem replicaClassTag_node1_ne_forge :
  replicaClassTag RCNode1 <> replicaClassTag RCForge.
Proof. discriminate. Qed.

Theorem replicaClassTag_node1_ne_luks :
  replicaClassTag RCNode1 <> replicaClassTag RCLuks.
Proof. discriminate. Qed.

Theorem replicaClassTag_forge_ne_luks :
  replicaClassTag RCForge <> replicaClassTag RCLuks.
Proof. discriminate. Qed.

Definition replicaClassesNotXor : Prop :=
  replicaClassTag RCNode0 <> replicaClassTag RCNode1 /\
  replicaClassTag RCNode0 <> replicaClassTag RCForge /\
  replicaClassTag RCNode0 <> replicaClassTag RCLuks /\
  replicaClassTag RCNode1 <> replicaClassTag RCForge /\
  replicaClassTag RCNode1 <> replicaClassTag RCLuks /\
  replicaClassTag RCForge <> replicaClassTag RCLuks.

Theorem replicaClassesNotXorHolds : replicaClassesNotXor.
Proof.
  repeat split; discriminate.
Qed.

Record ReplicaMeshSheaf : Type := mkReplicaMeshSheaf {
  sectionProbe : ReplicaClass -> nat
}.

Definition node0SampleSection (R : ReplicaMeshSheaf) : nat := sectionProbe R RCNode0.
Definition node1SampleSection (R : ReplicaMeshSheaf) : nat := sectionProbe R RCNode1.
Definition forgeSampleSection (R : ReplicaMeshSheaf) : nat := sectionProbe R RCForge.
Definition luksSampleSection  (R : ReplicaMeshSheaf) : nat := sectionProbe R RCLuks.

Definition sampleSectionAt (c : ReplicaClass) (R : ReplicaMeshSheaf) : nat :=
  sectionProbe R c.

Record ReplicaSectionBundle : Type := mkReplicaSectionBundle {
  sec_node0 : nat;
  sec_node1 : nat;
  sec_forge : nat;
  sec_luks  : nat
}.

Definition replicaCoalgebraObserve (R : ReplicaMeshSheaf) : ReplicaSectionBundle :=
  mkReplicaSectionBundle
    (node0SampleSection R)
    (node1SampleSection R)
    (forgeSampleSection R)
    (luksSampleSection R).

Theorem replicaCoalgebraObserve_components :
  forall (R : ReplicaMeshSheaf),
    sec_node0 (replicaCoalgebraObserve R) = node0SampleSection R /\
    sec_node1 (replicaCoalgebraObserve R) = node1SampleSection R /\
    sec_forge (replicaCoalgebraObserve R) = forgeSampleSection R /\
    sec_luks  (replicaCoalgebraObserve R) = luksSampleSection R.
Proof.
  intro R. repeat split; reflexivity.
Qed.

Theorem sampleSectionAt_node0 :
  forall (R : ReplicaMeshSheaf), sampleSectionAt RCNode0 R = node0SampleSection R.
Proof. intro R. reflexivity. Qed.

Theorem sampleSectionAt_node1 :
  forall (R : ReplicaMeshSheaf), sampleSectionAt RCNode1 R = node1SampleSection R.
Proof. intro R. reflexivity. Qed.

Theorem sampleSectionAt_forge :
  forall (R : ReplicaMeshSheaf), sampleSectionAt RCForge R = forgeSampleSection R.
Proof. intro R. reflexivity. Qed.

Theorem sampleSectionAt_luks :
  forall (R : ReplicaMeshSheaf), sampleSectionAt RCLuks R = luksSampleSection R.
Proof. intro R. reflexivity. Qed.

Definition witnessReplicaSheaf : ReplicaMeshSheaf :=
  mkReplicaMeshSheaf (fun c =>
    match c with
    | RCNode0 => 1
    | RCNode1 => 2
    | RCForge => 3
    | RCLuks  => 4
    end).

Theorem node0DoesNotCloseLuks :
  exists R : ReplicaMeshSheaf, node0SampleSection R <> luksSampleSection R.
Proof.
  exists witnessReplicaSheaf.
  unfold node0SampleSection, luksSampleSection, witnessReplicaSheaf.
  simpl. discriminate.
Qed.

Definition networkEgress (c : ReplicaClass) : list string :=
  match c with
  | RCLuks => []
  | _      => ["tailscale-admin"]
  end.

Theorem luks_network_egress_empty : networkEgress RCLuks = [].
Proof. reflexivity. Qed.

Theorem node0_network_egress_tailscale :
  networkEgress RCNode0 = ["tailscale-admin"].
Proof. reflexivity. Qed.

Record ReplicaHistoryMove : Type := mkReplicaHistoryMove {
  rhm_gateChecked  : Prop;
  rhm_mergeSafe    : Prop;
  rhm_provenanceOk : Prop
}.

Definition admissibleReplicaCoalgebra (h : ReplicaHistoryMove) : Prop :=
  rhm_gateChecked h /\ rhm_mergeSafe h /\ rhm_provenanceOk h.

Theorem admissibleReplicaCoalgebra_intro :
  forall (h : ReplicaHistoryMove),
    rhm_gateChecked h ->
    rhm_mergeSafe h ->
    rhm_provenanceOk h ->
    admissibleReplicaCoalgebra h.
Proof.
  intros h hg hm hp.
  exact (conj hg (conj hm hp)).
Qed.

End UMST_Urge_ReplicaCoalgebra.
