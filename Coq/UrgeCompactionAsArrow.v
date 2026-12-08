(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ===================================================================== *)
(*  UMST-Formal: UrgeCompactionAsArrow.v                                  *)
(*                                                                        *)
(*  Twin of Lean/Urge/CompactionAsArrow.lean: Landauer compaction as a    *)
(*  composite Excitement arrow paying MI and retaining its derivation     *)
(*  chain; delete-old-commits theater is positively refused.              *)
(*  Zero Axiom, Parameter or Admitted.                                    *)
(* ===================================================================== *)

From Stdlib Require Import Arith Bool List Lia.
Import ListNotations.
Require Import UMSTFormal.Concrete.Gate UMSTFormal.Constitutional UMSTFormal.UrgeAdmitKleisli.

Record DerivationChainWitness : Type := mkDerivationChainWitness {
  derivationChain : list nat
}.

Definition retainsChain (w : DerivationChainWitness) : Prop :=
  derivationChain w <> nil.

Definition retainsChainBool (w : DerivationChainWitness) : bool :=
  match derivationChain w with
  | nil => false
  | _ :: _ => true
  end.

Theorem retainsChainBool_true_iff (w : DerivationChainWitness) :
  retainsChainBool w = true <-> retainsChain w.
Proof.
  destruct w as [[| h t]]; unfold retainsChainBool, retainsChain; simpl.
  - split; [discriminate | intro H; exfalso; exact (H eq_refl)].
  - split.
    + intros _ H. discriminate H.
    + intros _. reflexivity.
Qed.

Record MiPaymentWitness : Type := mkMiPaymentWitness {
  miRequiredBits : nat;
  miPaidBits : nat
}.

Definition miPaid (m : MiPaymentWitness) : Prop :=
  0 < miPaidBits m /\ miRequiredBits m <= miPaidBits m.

Definition miPaidBool (m : MiPaymentWitness) : bool :=
  Nat.ltb 0 (miPaidBits m) && Nat.leb (miRequiredBits m) (miPaidBits m).

Theorem miPaidBool_true_iff (m : MiPaymentWitness) :
  miPaidBool m = true <-> miPaid m.
Proof.
  destruct m as [req paid]. unfold miPaidBool, miPaid; simpl.
  rewrite andb_true_iff, Nat.ltb_lt, Nat.leb_le. reflexivity.
Qed.

Record CompactionArrow : Type := mkCompactionArrow {
  compositeId : nat;
  compositeWitness : DerivationChainWitness;
  compositeSourceCommit : nat;
  compositeExcitementSelected : bool
}.

Inductive CompactionVerdict : Type := accept | reject.

Inductive CompactionAsArrowRefuse : Type :=
  | deleteOldCommitsTheater
  | miUnpaid
  | secondArgmin
  | missingDerivationWitness.

Record CompactionAttempt : Type := mkCompactionAttempt {
  attemptDeleteOldCommits : bool;
  attemptMi : MiPaymentWitness;
  attemptWitness : option DerivationChainWitness;
  attemptProvenanceIntact : bool;
  attemptExcitementSelected : bool
}.

Definition compactionArrowFromChain (cid : nat) (chain : list nat) (sourceCommit : nat)
  (excitementSelected : bool) : CompactionArrow + CompactionAsArrowRefuse :=
  match chain with
  | nil => inr missingDerivationWitness
  | _ :: _ => inl (mkCompactionArrow cid (mkDerivationChainWitness chain) sourceCommit excitementSelected)
  end.

Definition evaluateCompactionAttempt (a : CompactionAttempt) : CompactionVerdict :=
  if attemptDeleteOldCommits a then reject
  else if negb (miPaidBool (attemptMi a)) then reject
  else match attemptWitness a with
       | None => reject
       | Some w =>
           if retainsChainBool w then
             if attemptProvenanceIntact a then
               if attemptExcitementSelected a then accept else reject
             else reject
           else reject
       end.

Definition evaluateCompactionAttemptRefuse (a : CompactionAttempt) :
  CompactionVerdict + CompactionAsArrowRefuse :=
  if attemptDeleteOldCommits a then inr deleteOldCommitsTheater
  else if negb (miPaidBool (attemptMi a)) then inr miUnpaid
  else match attemptWitness a with
       | None => inr missingDerivationWitness
       | Some w =>
           if retainsChainBool w then
             if attemptProvenanceIntact a then
               if attemptExcitementSelected a then inl accept
               else inr missingDerivationWitness
             else inr missingDerivationWitness
           else inr missingDerivationWitness
       end.

Theorem evaluateCompactionAttemptRefuse_agrees (a : CompactionAttempt) :
  match evaluateCompactionAttemptRefuse a with
  | inl accept => evaluateCompactionAttempt a = accept
  | inl reject => evaluateCompactionAttempt a = reject
  | inr _ => evaluateCompactionAttempt a = reject
  end.
Proof.
  destruct a as [del mi wit prov exc].
  unfold evaluateCompactionAttemptRefuse, evaluateCompactionAttempt; simpl.
  destruct del; [reflexivity |].
  destruct (miPaidBool mi); [| reflexivity].
  destruct wit as [w |]; [| reflexivity].
  destruct (retainsChainBool w); [| reflexivity].
  destruct prov; [| reflexivity].
  destruct exc; reflexivity.
Qed.

Definition miPaymentFromLandauerBits (n : nat) : MiPaymentWitness :=
  mkMiPaymentWitness n n.

Theorem landauerBridgeMiPaidWhenNonzero (n : nat) (h : 0 < n) :
  miPaidBool (miPaymentFromLandauerBits n) = true.
Proof.
  apply miPaidBool_true_iff. unfold miPaid, miPaymentFromLandauerBits; simpl.
  split; [exact h | apply le_n].
Qed.

Definition compactionCompose := kleisli_compose.

Theorem compactionComposeAssocInherited (f g h : KleisliArrow) (s : ThermodynamicState) :
  compactionCompose (compactionCompose f g) h s = compactionCompose f (compactionCompose g h) s.
Proof.
  exact (kleisliComposeAssocAt f g h s).
Qed.

Definition fixtureMiPaid : MiPaymentWitness := mkMiPaymentWitness 2 4.
Definition fixtureWitness : DerivationChainWitness := mkDerivationChainWitness [1; 2; 3].
Definition fixtureAdmissible : CompactionAttempt :=
  mkCompactionAttempt false fixtureMiPaid (Some fixtureWitness) true true.
Definition fixtureDeleteOldCommits : CompactionAttempt :=
  mkCompactionAttempt true fixtureMiPaid (Some fixtureWitness) true true.
Definition fixtureMiUnpaid : CompactionAttempt :=
  mkCompactionAttempt false (mkMiPaymentWitness 2 0) (Some fixtureWitness) true true.

Theorem fixtureAdmissibleAccept : evaluateCompactionAttempt fixtureAdmissible = accept.
Proof. reflexivity. Qed.

Theorem fixtureDeleteOldCommitsReject : evaluateCompactionAttempt fixtureDeleteOldCommits = reject.
Proof. reflexivity. Qed.

Theorem fixtureMiUnpaidReject : evaluateCompactionAttempt fixtureMiUnpaid = reject.
Proof. reflexivity. Qed.

Theorem fixtureArrowFromChainOk :
  compactionArrowFromChain 42 [1; 2] 7 true =
    inl (mkCompactionArrow 42 (mkDerivationChainWitness [1; 2]) 7 true).
Proof. reflexivity. Qed.

Theorem fixtureArrowFromEmptyChainRefused :
  compactionArrowFromChain 1 nil 0 true = inr missingDerivationWitness.
Proof. reflexivity. Qed.

Theorem positiveRefuseNotSilent : evaluateCompactionAttempt fixtureDeleteOldCommits <> accept.
Proof. discriminate. Qed.

Theorem deleteOldCommitsRefused (a : CompactionAttempt) (h : attemptDeleteOldCommits a = true) :
  evaluateCompactionAttemptRefuse a = inr deleteOldCommitsTheater.
Proof.
  unfold evaluateCompactionAttemptRefuse. rewrite h. reflexivity.
Qed.
