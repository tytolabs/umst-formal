(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(** Twin of Lean/Urge/SdfCanonical.lean: a history action's behaviour is its canonical SDF bytes; byte-equal
    canonical SDFs are behaviour-equivalent; a history identity pair is admitted only when both actions are
    canonicalized, their SDFs equal and their content ids agree, each other case a typed refusal (an alias without
    canonicalization, an invented equivalence, a mismatch). Zero Axiom, Parameter or open proof obligations. *)

From Stdlib Require Import String Bool Arith.
Open Scope string_scope.

Record HistoryAction : Type := mkHistoryAction { bytes : string; canonicalized : bool; actionContentId : nat }.
Record HistoryIdentity : Type := mkHistoryIdentity { identity : HistoryAction; contentId : nat }.
Record SdfCanonicalWitness : Type := mkSdfCanonicalWitness { wBytes : string; wContentId : nat; wCanonicalized : bool }.
Record SdfCanonicalMorphism : Type := mkSdfCanonicalMorphism {
  morphismFrom : HistoryIdentity; toContentId : nat; morphismWitness : SdfCanonicalWitness; excitementSelected : bool }.

Inductive BehaviorEquivVerdict : Type := equivalent | distinct.
Inductive SdfCanonicalRefusal : Type :=
  | canonicalSdfMismatch (leftId rightId : nat) | aliasWithoutCanonicalization (payload : nat)
  | inventedEquivWithoutCanonical (contentId : nat) | secondArgmin | gateRejected (seq : nat).
Inductive SdfCanonicalVerdict : Type := admitted | aliasRefused | inventedEquivRefused | inadmissible.

Definition canonicalSdf (a : HistoryAction) : string := bytes a.
Definition historyContentId (a : HistoryAction) : nat := actionContentId a.
Definition canonicalSdfBeq (l r : HistoryAction) : bool := String.eqb (bytes l) (bytes r).
Definition behaviorEquivOf (l r : HistoryAction) : BehaviorEquivVerdict := if canonicalSdfBeq l r then equivalent else distinct.

Definition BehaviorEquiv (a b : HistoryAction) : Prop := canonicalSdf a = canonicalSdf b.

Theorem SDFCanonical (a b : HistoryAction) (h : canonicalSdf a = canonicalSdf b) : BehaviorEquiv a b.
Proof. exact h. Defined.

Record SdfCanonicalAdmissibilityConjunct : Type :=
  mkSdfConjunct { gateOk : bool; conjunctCanonicalized : bool; excitementPreserves : bool }.
Definition sdfCanonicalConjunctAdmits (c : SdfCanonicalAdmissibilityConjunct) : bool :=
  gateOk c && conjunctCanonicalized c && excitementPreserves c.
Definition evaluateAliasWithoutCanonicalization (aliasOnly : bool) : SdfCanonicalVerdict :=
  if aliasOnly then aliasRefused else admitted.
Definition evaluateInventedEquivWithoutCanonical (invented : bool) : SdfCanonicalVerdict :=
  if invented then inventedEquivRefused else admitted.
Definition witnessFromHistoryIdentity (h : HistoryIdentity) : SdfCanonicalWitness :=
  mkSdfCanonicalWitness (canonicalSdf (identity h)) (contentId h) (canonicalized (identity h)).

Definition sdfCanonicalTheorem (l r : HistoryAction) : BehaviorEquivVerdict + SdfCanonicalRefusal :=
  if negb (canonicalized l) then inr (aliasWithoutCanonicalization 0)
  else if negb (canonicalized r) then inr (aliasWithoutCanonicalization 0)
  else if canonicalSdfBeq l r then inl equivalent
  else inr (canonicalSdfMismatch (historyContentId l) (historyContentId r)).

Definition admitHistoryIdentityStep (l r : HistoryIdentity) (thm : BehaviorEquivVerdict + SdfCanonicalRefusal) :
  SdfCanonicalVerdict + SdfCanonicalRefusal :=
  match thm with
  | inr x => inr x
  | inl distinct => inr (canonicalSdfMismatch (historyContentId (identity l)) (historyContentId (identity r)))
  | inl equivalent =>
      if negb (Nat.eqb (contentId l) (historyContentId (identity l))) then inr (inventedEquivWithoutCanonical (contentId l))
      else if negb (Nat.eqb (contentId r) (historyContentId (identity r))) then inr (inventedEquivWithoutCanonical (contentId r))
      else if negb (Nat.eqb (contentId l) (contentId r)) then inr (canonicalSdfMismatch (contentId l) (contentId r))
      else inl admitted
  end.

Definition admitHistoryIdentity (l r : HistoryIdentity) (c : SdfCanonicalAdmissibilityConjunct) :
  SdfCanonicalVerdict + SdfCanonicalRefusal :=
  if negb (sdfCanonicalConjunctAdmits c) then inr (gateRejected 0)
  else admitHistoryIdentityStep l r (sdfCanonicalTheorem (identity l) (identity r)).

Definition applySdfCanonicalMorphism (i : HistoryIdentity) (to : nat) (c : SdfCanonicalAdmissibilityConjunct)
  (selected : bool) : SdfCanonicalMorphism + SdfCanonicalRefusal :=
  if negb (sdfCanonicalConjunctAdmits c) then inr (gateRejected (contentId i))
  else if negb (canonicalized (identity i)) then inr (aliasWithoutCanonicalization (contentId i))
  else if negb selected then inr (canonicalSdfMismatch (contentId i) to)
  else inl (mkSdfCanonicalMorphism i to (witnessFromHistoryIdentity i) selected).

Theorem sdfCanonicalAliasRefused : evaluateAliasWithoutCanonicalization true = aliasRefused.
Proof. reflexivity. Qed.
Theorem sdfCanonicalAdmittedWhenNotAlias : evaluateAliasWithoutCanonicalization false = admitted.
Proof. reflexivity. Qed.
Theorem sdfCanonicalInventedEquivRefused : evaluateInventedEquivWithoutCanonical true = inventedEquivRefused.
Proof. reflexivity. Qed.

Definition sdfCanonicalFixtureBytes : string := "sdf:v1:chair".
Definition sdfCanonicalFixtureContentId : nat := 12007.
Definition sdfCanonicalFixtureAction : HistoryAction := mkHistoryAction sdfCanonicalFixtureBytes true sdfCanonicalFixtureContentId.
Definition sdfCanonicalFixtureIdentity : HistoryIdentity := mkHistoryIdentity sdfCanonicalFixtureAction sdfCanonicalFixtureContentId.
Definition sdfCanonicalFixtureIdentitySame : HistoryIdentity := mkHistoryIdentity sdfCanonicalFixtureAction sdfCanonicalFixtureContentId.
Definition sdfCanonicalFixtureConjunct : SdfCanonicalAdmissibilityConjunct := mkSdfConjunct true true true.

Theorem sdfCanonicalFixtureCanonicalSdfId : canonicalSdf sdfCanonicalFixtureAction = sdfCanonicalFixtureBytes.
Proof. reflexivity. Qed.
Theorem sdfCanonicalFixtureByteEqualAdmitted :
  admitHistoryIdentity sdfCanonicalFixtureIdentity sdfCanonicalFixtureIdentitySame sdfCanonicalFixtureConjunct = inl admitted.
Proof. reflexivity. Qed.
Theorem sdfCanonicalFixtureApplyMorphismOk :
  applySdfCanonicalMorphism sdfCanonicalFixtureIdentity sdfCanonicalFixtureContentId sdfCanonicalFixtureConjunct true =
    inl (mkSdfCanonicalMorphism sdfCanonicalFixtureIdentity sdfCanonicalFixtureContentId
           (witnessFromHistoryIdentity sdfCanonicalFixtureIdentity) true).
Proof. reflexivity. Qed.
Theorem sdfCanonicalFixtureWitnessPreservesBytes :
  wBytes (witnessFromHistoryIdentity sdfCanonicalFixtureIdentity) = sdfCanonicalFixtureBytes.
Proof. reflexivity. Qed.
Theorem sdfCanonicalTheoremTautology (a : HistoryAction) (Hcanon : canonicalized a = true) :
  sdfCanonicalTheorem a a = inl equivalent.
Proof. unfold sdfCanonicalTheorem, canonicalSdfBeq. rewrite Hcanon, String.eqb_refl. reflexivity. Qed.
Theorem sdfCanonicalNamedIdentityTautology :
  SDFCanonical sdfCanonicalFixtureAction sdfCanonicalFixtureAction eq_refl = eq_refl.
Proof. reflexivity. Qed.
Theorem sdfCanonicalAliasNotAdmitted : evaluateAliasWithoutCanonicalization true <> admitted.
Proof. discriminate. Qed.
Theorem sdfCanonicalPositiveRefuseNotSilent : evaluateInventedEquivWithoutCanonical true <> admitted.
Proof. discriminate. Qed.
Theorem sdfCanonical_namedOnHistoryIdentity : contentId sdfCanonicalFixtureIdentity = sdfCanonicalFixtureContentId.
Proof. reflexivity. Qed.
