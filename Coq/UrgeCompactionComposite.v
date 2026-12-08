(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ===================================================================== *)
(*  UMST-Formal: UrgeCompactionComposite.v                                *)
(*                                                                        *)
(*  Twin of Lean/Urge/CompactionComposite.lean: compaction as composite   *)
(*  Excitement arrow with MI payment and derivation chain retention.      *)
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

Theorem miPaid_intro (m : MiPaymentWitness)
  (hp : 0 < miPaidBits m) (hr : miRequiredBits m <= miPaidBits m) :
  miPaid m.
Proof.
  exact (conj hp hr).
Qed.

Inductive CompactionCompositeRefusal : Type :=
  | gitGcTheater
  | deleteOldCommitsTheater
  | semanticSquashWithoutComposite
  | secondArgmin
  | miUnpaid.

Record CompactionAttempt : Type := mkCompactionAttempt {
  attemptDeleteOldCommits : bool;
  attemptMi : MiPaymentWitness;
  attemptWitness : option DerivationChainWitness;
  attemptProvenanceIntact : bool
}.

Definition evaluateCompactionAttempt (a : CompactionAttempt) :
  bool + CompactionCompositeRefusal :=
  if attemptDeleteOldCommits a then inr deleteOldCommitsTheater
  else if negb (miPaidBool (attemptMi a)) then inr miUnpaid
  else match attemptWitness a with
       | None => inr semanticSquashWithoutComposite
       | Some w =>
           if retainsChainBool w then
             if attemptProvenanceIntact a then inl true
             else inr semanticSquashWithoutComposite
           else inr semanticSquashWithoutComposite
       end.

Theorem gateCompactionMiRefuseDelete (a : CompactionAttempt)
  (h : attemptDeleteOldCommits a = true) :
  evaluateCompactionAttempt a = inr deleteOldCommitsTheater.
Proof.
  unfold evaluateCompactionAttempt. rewrite h. reflexivity.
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
