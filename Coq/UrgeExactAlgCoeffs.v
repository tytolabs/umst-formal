(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(** Twin of Lean/Urge/ExactAlgCoeffs.lean: an exact rational coefficient slot on the history carrier. A coefficient
    is admitted only with a non-zero denominator (a zero denominator is a typed refusal), its witness keeps its exact
    value, attaching it to a carrier sets the carrier's exact-algorithm factor, and a history move is admissible when
    its gate, denominator and provenance conditions hold. Over Coq/UrgeCarrierProduct.v; zero Axiom, Parameter or
    open proof obligations. *)

From Stdlib Require Import QArith ZArith.
Require Import UMSTFormal.Concrete.Gate UMSTFormal.UrgeAdmitKleisli UMSTFormal.UrgeCarrierProduct.

Open Scope Q_scope.

(** The exact rational coefficient: numerator, denominator and operation tag. *)
Record ExactAlgCoeff : Type := mkExactAlgCoeff { num : Z; den : nat; coeffOpTag : nat }.

(** Coefficients attached to a history-carrier content id. *)
Record CarrierExactAlgCoeffs : Type := mkCarrierExactAlgCoeffs { contentId : nat; coeff : ExactAlgCoeff }.

(** The witness a coefficient morphism preserves. *)
Record ExactAlgCoeffWitness : Type := mkExactAlgCoeffWitness { wContentId : nat; wValue : Q; wOpTag : nat }.

(** A coefficient morphism: an admitted carrier slot update. *)
Record ExactAlgCoeffMorphism : Type := mkExactAlgCoeffMorphism {
  morphismFrom : CarrierExactAlgCoeffs;
  morphismToCarrier : HistoryCarrier;
  morphismWitness : ExactAlgCoeffWitness;
  excitementSelected : bool
}.

(** The typed refusals of the coefficient slot. *)
Inductive ExactAlgCoeffsRefusal : Type :=
  | f64IdentityTheater | zeroDenominator | exactAlgAbsent | secondArgmin | gateRejected (seq : nat).

Inductive ExactAlgCoeffsVerdict : Type := admitted | f64TheaterRefused | zeroDenRefused | inadmissible.

(** The exact value num / den; Coq's rational division by zero is zero, as Lean's. *)
Definition exactAlgCoeffValue (c : ExactAlgCoeff) : Q := inject_Z (num c) / inject_Z (Z.of_nat (den c)).

Definition exactAlgCoeffDenNonzero (c : ExactAlgCoeff) : bool := negb (Nat.eqb (den c) 0).

Definition exactAlgCoeffToExactAlg (c : ExactAlgCoeff) : ExactAlg := mkExactAlg (exactAlgCoeffValue c) (coeffOpTag c).

Definition attachExactAlgCoeff (carrier : HistoryCarrier) (c : ExactAlgCoeff) : HistoryCarrier :=
  carrierMk (umstProj carrier) (stampProj carrier) (sdfFRepProj carrier) (exactAlgCoeffToExactAlg c)
    (witnessProj carrier).

Record ExactAlgCoeffAdmissibilityConjunct : Type :=
  mkConjunct { gateOk : bool; denNonzero : bool; excitementPreserves : bool }.

Definition exactAlgCoeffConjunctAdmits (c : ExactAlgCoeffAdmissibilityConjunct) : bool :=
  gateOk c && denNonzero c && excitementPreserves c.

Definition evaluateZeroDenominator (isZeroDen : bool) : ExactAlgCoeffsVerdict :=
  if isZeroDen then zeroDenRefused else admitted.

Definition witnessFromCarrierCoeffs (c : CarrierExactAlgCoeffs) : ExactAlgCoeffWitness :=
  mkExactAlgCoeffWitness (contentId c) (exactAlgCoeffValue (coeff c)) (coeffOpTag (coeff c)).

Definition admitCarrierExactAlg (c : CarrierExactAlgCoeffs) : CarrierExactAlgCoeffs + ExactAlgCoeffsRefusal :=
  if exactAlgCoeffDenNonzero (coeff c) then inl c else inr zeroDenominator.

Definition applyExactAlgCoeffMorphism (coeffs : CarrierExactAlgCoeffs) (carrier : HistoryCarrier)
  (conjunct : ExactAlgCoeffAdmissibilityConjunct) (selected : bool) : ExactAlgCoeffMorphism + ExactAlgCoeffsRefusal :=
  if negb (exactAlgCoeffConjunctAdmits conjunct) then inr (gateRejected 0)
  else match admitCarrierExactAlg coeffs with
       | inr r => inr r
       | inl a =>
           if negb selected then inr exactAlgAbsent
           else inl (mkExactAlgCoeffMorphism a (attachExactAlgCoeff carrier (coeff a)) (witnessFromCarrierCoeffs a) selected)
       end.

Definition exactAlgFixtureCoeff : ExactAlgCoeff := mkExactAlgCoeff 3 2 1.
Definition exactAlgFixtureZeroDen : ExactAlgCoeff := mkExactAlgCoeff 1 0 0.
Definition exactAlgFixtureCarrierCoeffs : CarrierExactAlgCoeffs := mkCarrierExactAlgCoeffs 1 exactAlgFixtureCoeff.
Definition exactAlgFixtureZeroDenCoeffs : CarrierExactAlgCoeffs := mkCarrierExactAlgCoeffs 1 exactAlgFixtureZeroDen.
Definition exactAlgFixtureState : ThermodynamicState := mkState 2400 0 0 0.
Definition exactAlgFixtureSnapshot : HistorySnapshot := mkSnapshot 1 exactAlgFixtureState.
Definition exactAlgFixtureStamp : UcrsStamp := wallOnlyStamp 42.
Definition exactAlgFixtureSdf : SdfFRep := mkSdfFRep 5381 1.
Definition exactAlgFixtureExactAlg : ExactAlg := exactAlgCoeffToExactAlg exactAlgFixtureCoeff.
Definition exactAlgFixtureCarrier : HistoryCarrier :=
  carrierMk exactAlgFixtureSnapshot exactAlgFixtureStamp exactAlgFixtureSdf exactAlgFixtureExactAlg satisfiedWitness.
Definition exactAlgFixtureConjunct : ExactAlgCoeffAdmissibilityConjunct := mkConjunct true true true.

Theorem exactAlgFixtureAdmitOk :
  admitCarrierExactAlg exactAlgFixtureCarrierCoeffs = inl exactAlgFixtureCarrierCoeffs.
Proof. reflexivity. Qed.

Theorem exactAlgFixtureZeroDenRefused :
  admitCarrierExactAlg exactAlgFixtureZeroDenCoeffs = inr zeroDenominator.
Proof. reflexivity. Qed.

Theorem exactAlgFixtureApplyMorphismOk :
  applyExactAlgCoeffMorphism exactAlgFixtureCarrierCoeffs exactAlgFixtureCarrier exactAlgFixtureConjunct true =
    inl (mkExactAlgCoeffMorphism exactAlgFixtureCarrierCoeffs
           (attachExactAlgCoeff exactAlgFixtureCarrier exactAlgFixtureCoeff)
           (witnessFromCarrierCoeffs exactAlgFixtureCarrierCoeffs) true).
Proof. reflexivity. Qed.

Theorem exactAlgFixtureWitnessPreservesValue :
  wValue (witnessFromCarrierCoeffs exactAlgFixtureCarrierCoeffs) = exactAlgCoeffValue exactAlgFixtureCoeff.
Proof. reflexivity. Qed.

Theorem exactAlgFixtureAttachPreservesExactAlg :
  exactAlgProj (attachExactAlgCoeff exactAlgFixtureCarrier exactAlgFixtureCoeff) = exactAlgFixtureExactAlg.
Proof. reflexivity. Qed.

Theorem exactAlgCoeffZeroDenNotAdmitted : evaluateZeroDenominator true <> admitted.
Proof. discriminate. Qed.

(** A history move of the coefficient slot and its three admission conditions. *)
Record ExactAlgCoeffsHistoryMove : Type := mkExactAlgCoeffsHistoryMove {
  prior : ThermodynamicState;
  post : ThermodynamicState;
  gateChecked : Prop;
  moveDenNonzero : Prop;
  provenanceOk : Prop
}.

Definition admissibleExactAlgCoeffs (h : ExactAlgCoeffsHistoryMove) : Prop :=
  gateChecked h /\ moveDenNonzero h /\ provenanceOk h.

Theorem admissibleExactAlgCoeffs_intro (h : ExactAlgCoeffsHistoryMove)
  (hg : gateChecked h) (hd : moveDenNonzero h) (hp : provenanceOk h) : admissibleExactAlgCoeffs h.
Proof. exact (conj hg (conj hd hp)). Qed.

Definition admitExactAlgCoeffs := admissibleExactAlgCoeffs.
