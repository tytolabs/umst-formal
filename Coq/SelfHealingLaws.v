(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ===================================================================== *)
(*  UMST-Formal: SelfHealingLaws.v                                        *)
(*                                                                        *)
(*  Twin of Lean/SelfHealingLaws.lean: the two laws self-healing          *)
(*  development rests on. (1) A defect class that a gate refuses in every *)
(*  instance stays gated: once the class gate is composed into the admit  *)
(*  gate, a history that grows by admitted events from a history without  *)
(*  an instance carries none at any later step (the safe set h = 0 is     *)
(*  forward invariant, from barrier_forward_invariant at g = 0 applied to *)
(*  the negated count), and a recurrence after the gate refutes the       *)
(*  gate's soundness. (2) A repair that erases b bits spends at least     *)
(*  b kT ln2Lower, ln2Lower = 6931471803/10^10 the rational lower         *)
(*  enclosure of ln 2 (ln 2 a parameter l >= ln2Lower as in               *)
(*  UnfoldTermination.v); two repairs in sequence spend at least the sum  *)
(*  of their floors.                                                      *)
(* ===================================================================== *)

From Stdlib Require Import QArith Lqa Reals Lra Lia List ZArith.
Import ListNotations.
Require Import UMSTFormal.LearningLoopLaws UMSTFormal.UnfoldTermination.

(* ---------------------------------------------------------------- *)
(* 2. A repair spends the enclosed Landauer floor                     *)
(* ---------------------------------------------------------------- *)

Section Repair.
Local Open Scope Q_scope.

(** Law 2: a repair erasing b bits of an erasure of bits >= b bits that costs at least bits kT l, l >= ln2Lower,
    spends at least b kT ln2Lower. *)
Theorem repair_spend_ge_enclosure (kT l W : Q) (b bits : nat) :
  0 <= kT -> ln2Lower <= l -> (b <= bits)%nat -> inject_Z (Z.of_nat bits) * (kT * l) <= W ->
  inject_Z (Z.of_nat b) * (kT * ln2Lower) <= W.
Proof. exact (erase_spend_ge_enclosure kT l W b bits). Qed.

(** Law 2: two repairs in sequence at one bath spend at least the sum of their floors. *)
Theorem repairs_compose_spend (kT l W1 W2 : Q) (b1 b2 bits1 bits2 : nat) :
  0 <= kT -> ln2Lower <= l -> (b1 <= bits1)%nat -> (b2 <= bits2)%nat ->
  inject_Z (Z.of_nat bits1) * (kT * l) <= W1 -> inject_Z (Z.of_nat bits2) * (kT * l) <= W2 ->
  inject_Z (Z.of_nat (b1 + b2)) * (kT * ln2Lower) <= W1 + W2.
Proof.
  intros hk hl hb1 hb2 h1 h2.
  pose proof (repair_spend_ge_enclosure kT l W1 b1 bits1 hk hl hb1 h1) as e1.
  pose proof (repair_spend_ge_enclosure kT l W2 b2 bits2 hk hl hb2 h2) as e2.
  assert (hs : inject_Z (Z.of_nat (b1 + b2)) * (kT * ln2Lower)
               == inject_Z (Z.of_nat b1) * (kT * ln2Lower) + inject_Z (Z.of_nat b2) * (kT * ln2Lower)).
  { rewrite Nat2Z.inj_add, inject_Z_plus. ring. }
  rewrite hs. apply Qplus_le_compat; assumption.
Qed.
End Repair.

(* ---------------------------------------------------------------- *)
(* 1. A gated defect class stays gated                                *)
(* ---------------------------------------------------------------- *)

Section Gate.
Variable E : Type.
Open Scope R_scope.

(** A gate g refuses every instance of the defect class D. *)
Definition refusesClass (g D : E -> bool) : Prop := forall e, D e = true -> g e = false.

(** The admit gate with the class gate composed in: both gates must admit the event. *)
Definition composedAdmit (base g : E -> bool) (e : E) : bool := andb (base e) (g e).

Lemma composedAdmit_iff (base g : E -> bool) (e : E) :
  composedAdmit base g e = true <-> base e = true /\ g e = true.
Proof. unfold composedAdmit. apply Bool.andb_true_iff. Qed.

(** The instances of the class D in a history: the value of h of the safe set h = 0. *)
Fixpoint defects (D : E -> bool) (h : list E) : nat :=
  match h with
  | [] => 0%nat
  | e :: es => ((if D e then 1 else 0) + defects D es)%nat
  end.

Lemma defects_snoc (D : E -> bool) (h : list E) (e : E) :
  defects D (h ++ [e]) = (defects D h + (if D e then 1 else 0))%nat.
Proof. induction h as [| x xs IH]; simpl; [lia | rewrite IH; lia]. Qed.

(** An event the composed gate admits is no instance of a class the class gate refuses. *)
Lemma admitted_is_no_instance (base g D : E -> bool) (e : E) :
  refusesClass g D -> composedAdmit base g e = true -> D e = false.
Proof.
  intros hr hadm. apply composedAdmit_iff in hadm. destruct hadm as [_ hg].
  destruct (D e) eqn:hd; [| reflexivity].
  rewrite (hr e hd) in hg. discriminate.
Qed.

(** Law 1: the history that grows by admitted events from a clean history carries no instance at any later step. *)
Theorem gated_class_stays_gated (base g D : E -> bool) :
  refusesClass g D ->
  forall (hist : nat -> list E) (ev : nat -> E),
    (forall k, hist (S k) = hist k ++ [ev k]) ->
    (forall k, composedAdmit base g (ev k) = true) ->
    defects D (hist 0%nat) = 0%nat ->
    forall k, defects D (hist k) = 0%nat.
Proof.
  intros hr hist ev hstep hadm h0.
  set (b := fun k : nat => - INR (defects D (hist k))).
  assert (hb : forall k, (1 - 0) * b k <= b (S k)).
  { intro k. unfold b. rewrite (hstep k), defects_snoc,
      (admitted_is_no_instance base g D (ev k) hr (hadm k)). simpl.
    rewrite Nat.add_0_r. lra. }
  assert (hb0 : 0 <= b 0%nat) by (unfold b; rewrite h0; simpl; lra).
  intro k.
  pose proof (barrier_forward_invariant b 0 ltac:(lra) hb hb0 k) as hk.
  unfold b in hk.
  destruct (defects D (hist k)) as [| n] eqn:hd; [reflexivity |].
  exfalso. pose proof (lt_0_INR (S n) (Nat.lt_0_succ n)). lra.
Qed.

(** Law 1: a recurrence after the gate refutes the gate's soundness. *)
Theorem recurrence_refutes_gate (base g D : E -> bool) (e : E) :
  composedAdmit base g e = true -> D e = true -> ~ refusesClass g D.
Proof.
  intros hadm hinst hr.
  pose proof (admitted_is_no_instance base g D e hr hadm) as h. rewrite hinst in h. discriminate.
Qed.

(** Law 1: a history that grows by admitted events from a clean history and later carries an instance refutes the
    gate's soundness. *)
Theorem recurrence_in_history_refutes_gate (base g D : E -> bool)
  (hist : nat -> list E) (ev : nat -> E) :
  (forall k, hist (S k) = hist k ++ [ev k]) ->
  (forall k, composedAdmit base g (ev k) = true) ->
  defects D (hist 0%nat) = 0%nat ->
  forall k, defects D (hist k) <> 0%nat -> ~ refusesClass g D.
Proof.
  intros hstep hadm h0 k hk hr.
  exact (hk (gated_class_stays_gated base g D hr hist ev hstep hadm h0 k)).
Qed.
End Gate.
