(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(** Twin of Lean/Urge/FrugalMi.lean: a frugal mutual-information observation on the paired local and mesh carrier.
    A Landauer-proof operation is refused and any other is an observation; the pairwise mutual information
    H(X) + H(Y) - H(X,Y) is defined when the joint entropy is at most the sum; an observation on the acting coalgebra
    is admitted only for a paired carrier, a positive mutual information and no witness deficit, each other case a
    typed refusal. Zero Axiom, Parameter or open proof obligations. *)

From Stdlib Require Import Arith Bool.

Record FrugalLocalState : Type := mkFrugalLocalState { commitHead : nat; entropyBits : nat }.
Record FrugalMeshState : Type := mkFrugalMeshState { replicaSeq : nat; gossipEntropyBits : nat }.
Record FrugalLocalMeshState : Type := mkFrugalLocalMeshState { localState : FrugalLocalState; meshState : FrugalMeshState }.

Inductive FrugalLocalMeshCoalgebra : Type :=
  | localOnly (l : FrugalLocalState) | meshOnly (m : FrugalMeshState) | paired (s : FrugalLocalMeshState).

Definition frugalCoalgebraRequiresPaired (c : FrugalLocalMeshCoalgebra) : bool :=
  match c with paired _ => true | _ => false end.

Definition frugalLocalMeshDeconstruct (s : FrugalLocalMeshState) : FrugalLocalMeshCoalgebra := paired s.

Record FrugalMiObservation : Type := mkFrugalMiObservation { requiredBits : nat; observedBits : nat }.

Inductive FrugalMiRefusal : Type :=
  | landauerProofRefused | landauerKernelForkRefused | mutualInformationZero | meshAbsentWhenPairedRequired
  | inconsistentEntropies | witnessDeficit (required observed : nat).

Inductive FrugalMiVerdict : Type := observationOk | verdictLandauerProofRefused | inadmissible.

Definition pairwiseMiBitsNat (hLocal hMesh jointEntropy : nat) : option nat :=
  let sum := hLocal + hMesh in if jointEntropy <=? sum then Some (sum - jointEntropy) else None.

Record FrugalMiAdmissibilityConjunct : Type :=
  mkFrugalConjunct { gateOk : bool; miPositive : bool; excitementPreserves : bool }.

Definition frugalConjunctAdmits (c : FrugalMiAdmissibilityConjunct) : bool :=
  gateOk c && miPositive c && excitementPreserves c.

Definition evaluateFrugalMiOperation (isLandauerProof : bool) : FrugalMiVerdict :=
  if isLandauerProof then verdictLandauerProofRefused else observationOk.

Definition refuseLandauerProof : FrugalMiRefusal := landauerProofRefused.
Definition refuseLandauerKernelFork : FrugalMiRefusal := landauerKernelForkRefused.

Definition frugalMiObservationMk (required observed : nat) : FrugalMiObservation := mkFrugalMiObservation required observed.

Definition observeFrugalMiFromCoalgebra (coalgebra : FrugalLocalMeshCoalgebra)
  (hLocal hMesh jointEntropy required observed : nat) (conjunct : FrugalMiAdmissibilityConjunct) :
  FrugalMiObservation + FrugalMiRefusal :=
  if negb (frugalConjunctAdmits conjunct) then inr inconsistentEntropies
  else if negb (frugalCoalgebraRequiresPaired coalgebra) then inr meshAbsentWhenPairedRequired
  else match pairwiseMiBitsNat hLocal hMesh jointEntropy with
       | None => inr inconsistentEntropies
       | Some mi =>
           if mi =? 0 then inr mutualInformationZero
           else if observed <? required then inr (witnessDeficit required observed)
           else inl (frugalMiObservationMk required observed)
       end.

Theorem frugalMiLandauerProofRefused : evaluateFrugalMiOperation true = verdictLandauerProofRefused.
Proof. reflexivity. Qed.
Theorem frugalMiObservationOkWhenNotLandauer : evaluateFrugalMiOperation false = observationOk.
Proof. reflexivity. Qed.
Theorem pairwiseMiFixturePaired : pairwiseMiBitsNat 4 3 5 = Some 2.
Proof. reflexivity. Qed.
Theorem pairwiseMiFixtureZero : pairwiseMiBitsNat 2 2 4 = Some 0.
Proof. reflexivity. Qed.

Definition frugalFixtureLocal : FrugalLocalState := mkFrugalLocalState 7 4.
Definition frugalFixtureMesh : FrugalMeshState := mkFrugalMeshState 3 3.
Definition frugalFixturePaired : FrugalLocalMeshState := mkFrugalLocalMeshState frugalFixtureLocal frugalFixtureMesh.
Definition frugalFixtureCoalgebra : FrugalLocalMeshCoalgebra := frugalLocalMeshDeconstruct frugalFixturePaired.
Definition frugalFixtureConjunct : FrugalMiAdmissibilityConjunct := mkFrugalConjunct true true true.

Theorem frugalFixturePairedObservationOk :
  observeFrugalMiFromCoalgebra frugalFixtureCoalgebra 4 3 5 2 2 frugalFixtureConjunct = inl (frugalMiObservationMk 2 2).
Proof. reflexivity. Qed.
Theorem frugalFixtureMeshAbsentRefused :
  observeFrugalMiFromCoalgebra (localOnly frugalFixtureLocal) 4 3 5 2 2 frugalFixtureConjunct =
    inr meshAbsentWhenPairedRequired.
Proof. reflexivity. Qed.
Theorem frugalFixtureMiZeroRefused :
  observeFrugalMiFromCoalgebra frugalFixtureCoalgebra 2 2 4 2 2 frugalFixtureConjunct = inr mutualInformationZero.
Proof. reflexivity. Qed.
Theorem frugalFixtureWitnessDeficitRefused :
  observeFrugalMiFromCoalgebra frugalFixtureCoalgebra 4 3 5 3 2 frugalFixtureConjunct = inr (witnessDeficit 3 2).
Proof. reflexivity. Qed.
Theorem frugalFixtureCoalgebraRequiresPaired : frugalCoalgebraRequiresPaired frugalFixtureCoalgebra = true.
Proof. reflexivity. Qed.
Theorem frugalMiPositiveRefuseNotSilent : evaluateFrugalMiOperation true <> observationOk.
Proof. discriminate. Qed.
Theorem frugalMiActingCoalgebraNotLandauerProof : refuseLandauerProof <> landauerKernelForkRefused.
Proof. discriminate. Qed.
