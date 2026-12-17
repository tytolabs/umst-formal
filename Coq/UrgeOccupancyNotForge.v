(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(** Twin of Lean/Urge/OccupancyNotForge.lean: the four Urge names (occupancy, forge, meta, Padma) stay unfused: each
    carries its own string tag, the tags are pairwise distinct, an attempted merge of two distinct names is a typed
    refusal and a held name an unfused verdict, and Padma is the fourth name, not a fifth. Zero Axiom, Parameter or
    open proof obligations. *)

From Stdlib Require Import String Arith Bool Lia.
Open Scope string_scope.

Record OccupancyName : Type := mkOccupancyName { occSurrogate : nat }.
Record ForgeName : Type := mkForgeName { forgeSurrogate : nat }.
Record MetaName : Type := mkMetaName { metaSurrogate : nat }.
Record PadmaName : Type := mkPadmaName { padmaSurrogate : nat }.

Inductive UrgeUnfusedName : Type :=
  | occupancy (o : OccupancyName) | forge (f : ForgeName) | meta (m : MetaName) | padma (p : PadmaName).

Definition urgeNameTag (n : UrgeUnfusedName) : nat :=
  match n with occupancy _ => 0 | forge _ => 1 | meta _ => 2 | padma _ => 3 end.

Definition urgeNameStringTag (n : UrgeUnfusedName) : string :=
  match n with occupancy _ => "occupancy" | forge _ => "forge" | meta _ => "meta" | padma _ => "padma" end.

Theorem occupancy_string_tag (o : OccupancyName) : urgeNameStringTag (occupancy o) = "occupancy".
Proof. reflexivity. Qed.
Theorem forge_string_tag (f : ForgeName) : urgeNameStringTag (forge f) = "forge".
Proof. reflexivity. Qed.
Theorem meta_string_tag (m : MetaName) : urgeNameStringTag (meta m) = "meta".
Proof. reflexivity. Qed.
Theorem padma_string_tag (p : PadmaName) : urgeNameStringTag (padma p) = "padma".
Proof. reflexivity. Qed.

Theorem occupancy_tag_ne_forge :
  urgeNameStringTag (occupancy (mkOccupancyName 1)) <> urgeNameStringTag (forge (mkForgeName 2)).
Proof. discriminate. Qed.
Theorem occupancy_tag_ne_meta :
  urgeNameStringTag (occupancy (mkOccupancyName 1)) <> urgeNameStringTag (meta (mkMetaName 3)).
Proof. discriminate. Qed.
Theorem occupancy_tag_ne_padma :
  urgeNameStringTag (occupancy (mkOccupancyName 1)) <> urgeNameStringTag (padma (mkPadmaName 4)).
Proof. discriminate. Qed.
Theorem forge_tag_ne_meta :
  urgeNameStringTag (forge (mkForgeName 2)) <> urgeNameStringTag (meta (mkMetaName 3)).
Proof. discriminate. Qed.
Theorem forge_tag_ne_padma :
  urgeNameStringTag (forge (mkForgeName 2)) <> urgeNameStringTag (padma (mkPadmaName 4)).
Proof. discriminate. Qed.
Theorem meta_tag_ne_padma :
  urgeNameStringTag (meta (mkMetaName 3)) <> urgeNameStringTag (padma (mkPadmaName 4)).
Proof. discriminate. Qed.
Theorem padma_tag_ne_occupancy :
  urgeNameStringTag (padma (mkPadmaName 4)) <> urgeNameStringTag (occupancy (mkOccupancyName 1)).
Proof. discriminate. Qed.

Definition fourNamesUnfused : Prop :=
  urgeNameStringTag (occupancy (mkOccupancyName 1)) <> urgeNameStringTag (forge (mkForgeName 2)) /\
  urgeNameStringTag (forge (mkForgeName 2)) <> urgeNameStringTag (meta (mkMetaName 3)) /\
  urgeNameStringTag (meta (mkMetaName 3)) <> urgeNameStringTag (padma (mkPadmaName 4)) /\
  urgeNameStringTag (padma (mkPadmaName 4)) <> urgeNameStringTag (occupancy (mkOccupancyName 1)).

Theorem fourNamesUnfusedHolds : fourNamesUnfused.
Proof. exact (conj occupancy_tag_ne_forge (conj forge_tag_ne_meta (conj meta_tag_ne_padma padma_tag_ne_occupancy))). Qed.

Definition classifyUrgeName (n : UrgeUnfusedName) : UrgeUnfusedName := n.

Inductive FusionRefused : Type :=
  | occupancyForge | occupancyMeta | occupancyPadma | forgeMeta | forgePadma | metaPadma | sameDiscriminant.

Inductive OccupancyNotForgeVerdict : Type := unfusedOk | fusionRefused.

Definition evaluateNameFusion (attemptMerge : bool) : OccupancyNotForgeVerdict :=
  if attemptMerge then fusionRefused else unfusedOk.

Theorem evaluate_name_fusion_refused_when_attempt : evaluateNameFusion true = fusionRefused.
Proof. reflexivity. Qed.
Theorem evaluate_name_fusion_ok_when_hold : evaluateNameFusion false = unfusedOk.
Proof. reflexivity. Qed.

Definition tryMerge (a b : UrgeUnfusedName) : FusionRefused :=
  match a, b with
  | occupancy _, forge _ | forge _, occupancy _ => occupancyForge
  | occupancy _, meta _ | meta _, occupancy _ => occupancyMeta
  | occupancy _, padma _ | padma _, occupancy _ => occupancyPadma
  | forge _, meta _ | meta _, forge _ => forgeMeta
  | forge _, padma _ | padma _, forge _ => forgePadma
  | meta _, padma _ | padma _, meta _ => metaPadma
  | _, _ => sameDiscriminant
  end.

Theorem try_merge_occupancy_forge_refused (o : OccupancyName) (f : ForgeName) : tryMerge (occupancy o) (forge f) = occupancyForge.
Proof. reflexivity. Qed.
Theorem try_merge_padma_occupancy_refused (p : PadmaName) (o : OccupancyName) : tryMerge (padma p) (occupancy o) = occupancyPadma.
Proof. reflexivity. Qed.

Record OccupancyNotForgeConjunct : Type :=
  mkOnfConjunct { fourNamesDistinct : bool; conjunctFusionRefused : bool; excitementPreserves : bool }.
Definition onfConjunctAdmits (c : OccupancyNotForgeConjunct) : bool :=
  fourNamesDistinct c && conjunctFusionRefused c && excitementPreserves c.
Definition onfFixtureConjunct : OccupancyNotForgeConjunct := mkOnfConjunct true true true.

Theorem onf_fixture_conjunct_admits : onfConjunctAdmits onfFixtureConjunct = true.
Proof. reflexivity. Qed.

Definition onfFixtureOccName : UrgeUnfusedName := occupancy (mkOccupancyName 1).
Definition onfFixtureForgeName : UrgeUnfusedName := forge (mkForgeName 2).
Definition onfFixtureMetaName : UrgeUnfusedName := meta (mkMetaName 3).
Definition onfFixturePadmaName : UrgeUnfusedName := padma (mkPadmaName 4).

Theorem onf_fixture_four_tags_distinct :
  urgeNameTag onfFixtureOccName <> urgeNameTag onfFixtureForgeName /\
  urgeNameTag onfFixtureForgeName <> urgeNameTag onfFixtureMetaName /\
  urgeNameTag onfFixtureMetaName <> urgeNameTag onfFixturePadmaName /\
  urgeNameTag onfFixturePadmaName <> urgeNameTag onfFixtureOccName.
Proof. repeat split; discriminate. Qed.

Theorem onf_fixture_occupancy_forge_merge_refused : tryMerge onfFixtureOccName onfFixtureForgeName = occupancyForge.
Proof. reflexivity. Qed.
Theorem onf_fixture_padma_occupancy_merge_refused : tryMerge onfFixturePadmaName onfFixtureOccName = occupancyPadma.
Proof. reflexivity. Qed.
Theorem occupancy_not_forge_positive_refuse_not_silent : evaluateNameFusion true <> unfusedOk.
Proof. discriminate. Qed.

Definition occupancyNotForgeMarker : string := "urge_int_occupancy_not_forge_v1".

Theorem occupancyNotForgeMarkerNonempty : String.length occupancyNotForgeMarker > 0.
Proof. simpl. lia. Qed.

Theorem padma_not_fifth_urge_name : urgeNameTag onfFixturePadmaName = 3.
Proof. reflexivity. Qed.
