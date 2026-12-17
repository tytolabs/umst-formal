(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(** Twin of Lean/Urge/CarrierProduct.lean: the repository history carrier is the product of five factors (the UMST
    history snapshot, the ucrs stamp, the SDF/FRep digest, the exact rational algorithm slot and the invariant
    witness); its projections round-trip the constructor, a stamp extended along a transition keeps its ucrs
    sequence, and recovery on a carrier head is the selection of Coq/Excitement.v. Zero Axiom, Parameter or
    open proof obligations. *)

From Stdlib Require Import QArith List.
Require Import UMSTFormal.Concrete.Gate UMSTFormal.Excitement UMSTFormal.UrgeAdmitKleisli.

Open Scope Q_scope.

(** The ucrs stamp tier: wall only, or wall with a ucrs sequence. *)
Inductive StampTier : Type := wallOnly | wallPlusSeq.

(** A ucrs observation stamp: the wall chronology and the optional ucrs sequence. *)
Record UcrsStamp : Type := mkUcrsStamp {
  observedAtWall : nat;
  ucrsSeq : option nat;
  tier : StampTier
}.

Definition wallOnlyStamp (wall : nat) : UcrsStamp := mkUcrsStamp wall None wallOnly.

Definition wallPlusSeqStamp (wall seq : nat) : UcrsStamp := mkUcrsStamp wall (Some seq) wallPlusSeq.

(** The SDF canonical digest and the FRep grain. *)
Record SdfFRep : Type := mkSdfFRep { canonicalDigest : nat; frepGrain : nat }.

(** The exact rational algorithm slot. *)
Record ExactAlg : Type := mkExactAlg { value : Q; opTag : nat }.

(** The invariant witness bundle. *)
Record InvariantWitness : Type := mkInvariantWitness { satisfied : bool; marginH : Q; witnessProp : Prop }.

Definition satisfiedWitness : InvariantWitness := mkInvariantWitness true 0 True.

Definition rejectedWitness : InvariantWitness := mkInvariantWitness false 0 False.

(** The history carrier: the product of five factors. *)
Record HistoryCarrier : Type := mkHistoryCarrier {
  umst : HistorySnapshot;
  stamp : UcrsStamp;
  sdfFRep : SdfFRep;
  exactAlg : ExactAlg;
  witness : InvariantWitness
}.

Definition umstProj (c : HistoryCarrier) : HistorySnapshot := umst c.
Definition stampProj (c : HistoryCarrier) : UcrsStamp := stamp c.
Definition sdfFRepProj (c : HistoryCarrier) : SdfFRep := sdfFRep c.
Definition exactAlgProj (c : HistoryCarrier) : ExactAlg := exactAlg c.
Definition witnessProj (c : HistoryCarrier) : InvariantWitness := witness c.

Definition carrierMk (h : HistorySnapshot) (s : UcrsStamp) (d : SdfFRep) (a : ExactAlg) (w : InvariantWitness) :
  HistoryCarrier := mkHistoryCarrier h s d a w.

Theorem carrierMk_umstProj h s d a w : umstProj (carrierMk h s d a w) = h.
Proof. reflexivity. Qed.

Theorem carrierMk_stampProj h s d a w : stampProj (carrierMk h s d a w) = s.
Proof. reflexivity. Qed.

Theorem carrierMk_sdfFRepProj h s d a w : sdfFRepProj (carrierMk h s d a w) = d.
Proof. reflexivity. Qed.

Theorem carrierMk_exactAlgProj h s d a w : exactAlgProj (carrierMk h s d a w) = a.
Proof. reflexivity. Qed.

Theorem carrierMk_witnessProj h s d a w : witnessProj (carrierMk h s d a w) = w.
Proof. reflexivity. Qed.

(** A carrier is well formed when its stamp carries a wall time and its witness margin is non-negative. *)
Definition carrierWellFormed (c : HistoryCarrier) : Prop :=
  (0 < observedAtWall (stamp c))%nat /\ 0 <= marginH (witness c).

(** The append-only extension of a stamp along a history transition. *)
Definition extendStamp (prior : UcrsStamp) (postWall : nat) : UcrsStamp :=
  match ucrsSeq prior with
  | None => wallOnlyStamp postWall
  | Some seq => wallPlusSeqStamp postWall seq
  end.

Theorem extendStamp_preserves_seq (prior : UcrsStamp) (postWall : nat) :
  ucrsSeq (extendStamp prior postWall) = ucrsSeq prior.
Proof. unfold extendStamp. destruct (ucrsSeq prior); reflexivity. Qed.

(** The carrier along a history transition: the post snapshot and the extended stamp. *)
Definition carrierAlongTransition (t : HistoryTransition) (prior : HistoryCarrier)
  (_ : commitId (umst prior) = commitId (htPrior t)) (postWall : nat) : HistoryCarrier :=
  mkHistoryCarrier (htPost t) (extendStamp (stamp prior) postWall) (sdfFRep prior) (exactAlg prior) (witness prior).

(** Recovery on a carrier head is the selection of Excitement, with no second argmin. *)
Definition carrierSelect (jointFreeEnergy : ThermodynamicState -> Q) (head : ThermodynamicState)
  (cands : list (Cand head)) : Cand head + Residue :=
  select jointFreeEnergy head cands.

Definition carrierRecovery (jointFreeEnergy : ThermodynamicState -> Q) (head : ThermodynamicState)
  (successors : list (Cand head)) : Cand head + Residue :=
  carrierSelect jointFreeEnergy head successors.
