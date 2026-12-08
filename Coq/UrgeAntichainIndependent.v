(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(**
  UMST-Formal: Coq/UrgeAntichainIndependent.v

  Rocq/Coq twin of [Lean/Urge/AntichainIndependent.lean].
  Meso acting Urge — §22.2 prefix conflict graph independent set:
  Urge witnesses prefix conflict-graph independent sets and composes
  Excitement selection; never forks greedy allocate.
*)

From Stdlib Require Import Bool Arith List.
Import ListNotations.

Module UMST_Urge_AntichainIndependent.

Record AntichainWritePath : Type := mkAntichainWritePath {
  awp_zone   : nat;
  awp_suffix : nat
}.

Record ConflictCell : Type := mkConflictCell {
  cc_id       : nat;
  cc_writeSet : list AntichainWritePath
}.

Record ConflictEdge : Type := mkConflictEdge {
  ce_left  : nat;
  ce_right : nat
}.

Record ConflictGraph : Type := mkConflictGraph {
  cg_nodes : list nat;
  cg_edges : list ConflictEdge
}.

Inductive IndependentSetVerdict : Type :=
  | ISAdmit.

Inductive AntichainIndependentRefusal : Type :=
  | AIRForkAllocateRefused
  | AIRSecondArgminRefused
  | AIRNotIndependentSet
  | AIRConflictingNeighbor
  | AIRGreedyMisTheater.

Inductive AntichainIndependentVerdict : Type :=
  | AIVIndependentAdmit
  | AIVForkAllocateRefused
  | AIVGreedyMisRefused
  | AIVSecondArgminRefused.

Record AntichainAdmissibilityConjunct : Type := mkAntichainAdmissibilityConjunct {
  aac_independentOk       : bool;
  aac_noForkAllocate      : bool;
  aac_excitementPreserves : bool
}.

Definition antichainConjunctAdmits (c : AntichainAdmissibilityConjunct) : bool :=
  andb (andb (aac_independentOk c) (aac_noForkAllocate c)) (aac_excitementPreserves c).

Definition antichainPathsConflictSingle (p q : AntichainWritePath) : bool :=
  Nat.eqb (awp_zone p) (awp_zone q).

Definition antichainPathsConflict (left right : list AntichainWritePath) : bool :=
  existsb (fun p => existsb (fun q => antichainPathsConflictSingle p q) right) left.

Definition canonicalConflictEdge (a b : nat) : ConflictEdge :=
  if Nat.ltb b a then mkConflictEdge b a else mkConflictEdge a b.

Definition edgeHitsSelected (e : ConflictEdge) (selected : list nat) : bool :=
  andb (existsb (fun n => Nat.eqb n (ce_left e)) selected)
       (existsb (fun n => Nat.eqb n (ce_right e)) selected).

Definition isIndependentSet (edges : list ConflictEdge) (selected : list nat) : bool :=
  forallb (fun e => negb (edgeHitsSelected e selected)) edges.

Definition validateIndependentSet (g : ConflictGraph) (selected : list nat)
    : IndependentSetVerdict + AntichainIndependentRefusal :=
  if isIndependentSet (cg_edges g) selected then inl ISAdmit
  else inr AIRNotIndependentSet.

Definition admitAntichainMember (incumbent candidate : ConflictCell)
    : IndependentSetVerdict + AntichainIndependentRefusal :=
  if antichainPathsConflict (cc_writeSet incumbent) (cc_writeSet candidate) then
    inr AIRConflictingNeighbor
  else
    inl ISAdmit.

Definition evaluateAntichainOperation (forkAllocate : bool) : AntichainIndependentVerdict :=
  if forkAllocate then AIVForkAllocateRefused else AIVIndependentAdmit.

Theorem evaluateAntichainOperation_forkRefused :
  evaluateAntichainOperation true = AIVForkAllocateRefused.
Proof. reflexivity. Qed.

Theorem evaluateAntichainOperation_witnessAdmit :
  evaluateAntichainOperation false = AIVIndependentAdmit.
Proof. reflexivity. Qed.

Definition aiPathZoneA  : AntichainWritePath := mkAntichainWritePath 1 0.
Definition aiPathZoneAX : AntichainWritePath := mkAntichainWritePath 1 1.
Definition aiPathZoneAY : AntichainWritePath := mkAntichainWritePath 1 2.

Definition aiFixtureAccept  : ConflictCell := mkConflictCell 0 [aiPathZoneA].
Definition aiFixtureRefuseA : ConflictCell := mkConflictCell 1 [aiPathZoneAX].
Definition aiFixtureRefuseB : ConflictCell := mkConflictCell 2 [aiPathZoneAY].

Definition aiFixtureEdge01 : ConflictEdge := canonicalConflictEdge 0 1.
Definition aiFixtureEdge02 : ConflictEdge := canonicalConflictEdge 0 2.
Definition aiFixtureEdge12 : ConflictEdge := canonicalConflictEdge 1 2.

Definition aiFixtureGraph : ConflictGraph :=
  mkConflictGraph [0; 1; 2] [aiFixtureEdge01; aiFixtureEdge02; aiFixtureEdge12].

Definition aiFixtureConjunct : AntichainAdmissibilityConjunct :=
  mkAntichainAdmissibilityConjunct true true true.

Theorem aiFixture_acceptOnlyIndependent :
  validateIndependentSet aiFixtureGraph [0] = inl ISAdmit.
Proof. reflexivity. Qed.

Theorem aiFixture_acceptRefuseA_conflicts :
  admitAntichainMember aiFixtureAccept aiFixtureRefuseA = inr AIRConflictingNeighbor.
Proof. reflexivity. Qed.

Theorem aiFixture_acceptRefuseB_conflicts :
  admitAntichainMember aiFixtureAccept aiFixtureRefuseB = inr AIRConflictingNeighbor.
Proof. reflexivity. Qed.

Theorem aiFixture_pathsConflict_acceptA :
  antichainPathsConflict (cc_writeSet aiFixtureAccept) (cc_writeSet aiFixtureRefuseA) = true.
Proof. reflexivity. Qed.

Theorem aiFixture_notIndependentPair :
  validateIndependentSet aiFixtureGraph [0; 1] = inr AIRNotIndependentSet.
Proof. reflexivity. Qed.

Theorem aiFixture_conjunctAdmits :
  antichainConjunctAdmits aiFixtureConjunct = true.
Proof. reflexivity. Qed.

Record AntichainHistoryMove : Type := mkAntichainHistoryMove {
  ahm_independentOk       : Prop;
  ahm_noForkAllocate      : Prop;
  ahm_excitementPreserves : Prop
}.

Definition admissibleAntichainIndependent (h : AntichainHistoryMove) : Prop :=
  ahm_independentOk h /\ ahm_noForkAllocate h /\ ahm_excitementPreserves h.

Theorem admissibleAntichainIndependent_intro :
  forall (h : AntichainHistoryMove),
    ahm_independentOk h ->
    ahm_noForkAllocate h ->
    ahm_excitementPreserves h ->
    admissibleAntichainIndependent h.
Proof.
  intros h hi hf he.
  exact (conj hi (conj hf he)).
Qed.

Theorem antichainIndependent_positiveRefuseNotSilent :
  evaluateAntichainOperation true <> AIVIndependentAdmit.
Proof. discriminate. Qed.

End UMST_Urge_AntichainIndependent.
