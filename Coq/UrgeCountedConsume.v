(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)

(* ===================================================================== *)
(*  UMST-Formal: UrgeCountedConsume.v                                    *)
(*                                                                        *)
(*  Constructive Coq twin of Lean/UrgeCountedConsume.lean (all 13 items).*)
(* ===================================================================== *)

From Stdlib Require Import Bool PeanoNat List.
Import ListNotations.

Inductive CountedDomainProvenance : Type := CDCounted.

Record CountedDomain := mkCountedDomain {
  cd_scope       : list nat;
  cd_cardinality : nat;
  cd_exclusions  : list nat;
  cd_provenance  : CountedDomainProvenance;
}.

Record CountedScannedClaim (V : Type) := mkCountedScannedClaim {
  csc_value  : V;
  csc_domain : CountedDomain;
}.

Record CountedScanWalk := mkCountedScanWalk {
  csw_scope      : list nat;
  csw_exclusions : list nat;
}.

Definition countedScanWalkEmpty : CountedScanWalk := mkCountedScanWalk [] [].

Definition countedNatInb (n : nat) (l : list nat) : bool :=
  existsb (Nat.eqb n) l.

Definition countedScanTouch (w : CountedScanWalk) (pathId : nat) : CountedScanWalk :=
  if countedNatInb pathId (csw_scope w) then w
  else mkCountedScanWalk (pathId :: csw_scope w) (csw_exclusions w).

Inductive CountedDomainError : Type :=
  | HandFilledRefused
  | CardinalityMismatch (declared counted : nat)
  | EmptyScan.

Inductive CountedConsumeRefusal : Type :=
  | AuthorDomainNew
  | HandFilledDomain
  | RefusalEmptyScan
  | SecondArgmin.

Inductive CountedConsumeVerdict : Type :=
  | ScanOk
  | AuthorDomainRefused
  | HandFillRefused
  | Inadmissible.

Inductive CountedConsumeAdmit : Type :=
  | CCA_Admitted
  | Refused (reason : CountedConsumeRefusal).

Definition countedCardinalityFromWalk (w : CountedScanWalk) : nat :=
  length (csw_scope w).

Definition countedDomainFromWalk (w : CountedScanWalk) : CountedDomain :=
  mkCountedDomain (csw_scope w) (countedCardinalityFromWalk w) (csw_exclusions w) CDCounted.

Definition verifyCountedDomain (d : CountedDomain) : CountedDomain + CountedDomainError :=
  match cd_provenance d with
  | CDCounted =>
    if Nat.eqb (cd_cardinality d) (length (cd_scope d)) then inl d
    else inr (CardinalityMismatch (cd_cardinality d) (length (cd_scope d)))
  end.

Definition scanCountingFinalize (w : CountedScanWalk) : CountedDomain + CountedDomainError :=
  if Nat.eqb (countedCardinalityFromWalk w) 0 then inr EmptyScan
  else verifyCountedDomain (countedDomainFromWalk w).

Definition scanCounting {V : Type} (w : CountedScanWalk) (value : V)
  : CountedScannedClaim V + CountedDomainError :=
  match scanCountingFinalize w with
  | inl d => inl (mkCountedScannedClaim V value d)
  | inr e => inr e
  end.

Definition evaluateCountedDomainOperation (authorConstruct : bool) : CountedConsumeVerdict :=
  if authorConstruct then AuthorDomainRefused else ScanOk.

Definition domainToAdmit (d : CountedDomain) : CountedConsumeAdmit :=
  match verifyCountedDomain d with
  | inl _ => CCA_Admitted
  | inr HandFilledRefused => Refused HandFilledDomain
  | inr (CardinalityMismatch _ _) => Refused HandFilledDomain
  | inr EmptyScan => Refused RefusalEmptyScan
  end.

Definition admitScannedClaim {V : Type} (claim : CountedScannedClaim V) : CountedConsumeAdmit :=
  domainToAdmit (csc_domain V claim).

Record CountedAdmissibilityConjunct := mkCountedAdmissibilityConjunct {
  cac_gateOk              : bool;
  cac_scannerEmitted      : bool;
  cac_excitementPreserves : bool;
}.

Definition countedConjunctAdmits (c : CountedAdmissibilityConjunct) : bool :=
  andb (andb (cac_gateOk c) (cac_scannerEmitted c)) (cac_excitementPreserves c).

Definition applyCountedConsumeMorphism {V : Type} (claim : CountedScannedClaim V)
    (conjunct : CountedAdmissibilityConjunct) (excitementSelected authorConstruct : bool)
  : CountedScannedClaim V + CountedConsumeRefusal :=
  if authorConstruct then inr AuthorDomainNew
  else if negb (countedConjunctAdmits conjunct) then inr HandFilledDomain
  else
    match verifyCountedDomain (csc_domain V claim) with
    | inr _ => inr HandFilledDomain
    | inl _ =>
      if negb excitementSelected then inr SecondArgmin
      else inl claim
    end.

Definition countedFixtureWalk : CountedScanWalk :=
  countedScanTouch (countedScanTouch countedScanWalkEmpty 1) 2.

Definition countedFixtureDomain : CountedDomain :=
  countedDomainFromWalk countedFixtureWalk.

Definition countedFixtureClaim : CountedScannedClaim nat :=
  mkCountedScannedClaim nat 7 countedFixtureDomain.

Definition countedFixtureConjunct : CountedAdmissibilityConjunct :=
  mkCountedAdmissibilityConjunct true true true.

Definition countedFixtureHandFilled : CountedDomain :=
  mkCountedDomain [1; 2] 11809 [] CDCounted.

Record CountedHistoryMove := mkCountedHistoryMove {
  chm_gateChecked    : Prop;
  chm_scannerEmitted : Prop;
  chm_provenanceOk   : Prop;
}.

(* Predicate 1: admissibleCountedConsume *)
Definition admissibleCountedConsume (h : CountedHistoryMove) : Prop :=
  chm_gateChecked h /\ chm_scannerEmitted h /\ chm_provenanceOk h.

(* ---- All 12 Theorems ---- *)

Theorem countedAuthorDomainRefused :
  evaluateCountedDomainOperation true = AuthorDomainRefused.
Proof. reflexivity. Qed.

Theorem countedScanOkWhenNotAuthor :
  evaluateCountedDomainOperation false = ScanOk.
Proof. reflexivity. Qed.

Theorem scanCountingFinalizeEmpty :
  scanCountingFinalize countedScanWalkEmpty = inr EmptyScan.
Proof. reflexivity. Qed.

Theorem countedFixtureScannerEmittedOk :
  verifyCountedDomain countedFixtureDomain = inl countedFixtureDomain.
Proof. reflexivity. Qed.

Theorem countedFixtureHandFillRefused :
  domainToAdmit countedFixtureHandFilled = Refused HandFilledDomain.
Proof. reflexivity. Qed.

Theorem countedFixtureAuthorDomainRefused :
  applyCountedConsumeMorphism countedFixtureClaim countedFixtureConjunct true true =
    inr AuthorDomainNew.
Proof. reflexivity. Qed.

Theorem countedFixtureApplyMorphismOk :
  applyCountedConsumeMorphism countedFixtureClaim countedFixtureConjunct true false =
    inl countedFixtureClaim.
Proof. reflexivity. Qed.

Theorem countedFixtureAdmitScannedClaimOk :
  admitScannedClaim countedFixtureClaim = CCA_Admitted.
Proof. reflexivity. Qed.

Theorem countedFixtureScanCountingOk :
  scanCounting countedFixtureWalk 7 = inl countedFixtureClaim.
Proof. reflexivity. Qed.

Theorem countedFixtureCardinalityMatchesScope :
  cd_cardinality countedFixtureDomain = length (cd_scope countedFixtureDomain).
Proof. reflexivity. Qed.

Theorem admissibleCountedConsume_intro (h : CountedHistoryMove)
    (hg : chm_gateChecked h) (hs : chm_scannerEmitted h) (hp : chm_provenanceOk h) :
  admissibleCountedConsume h.
Proof. split; [assumption | split; assumption]. Qed.

Theorem countedConsumePositiveRefuseNotSilent :
  evaluateCountedDomainOperation true <> ScanOk.
Proof. intro H. discriminate H. Qed.
