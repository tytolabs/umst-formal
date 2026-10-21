(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ===================================================================== *)
(*  UMST-Formal: GSetFold.v                                               *)
(*                                                                        *)
(*  Twin of Lean/GSetFold.lean: the append-only fold of the Live Board's   *)
(*  ledger rows is a grow-only set. A row names its id and the ids it      *)
(*  references; the state is a list compared by membership, so no          *)
(*  extensionality enters. (1) Any permutation of the rows folds to the    *)
(*  same state. (2) A property every appended row has, every row of the    *)
(*  state has. (3) A target that has arrived stays arrived in every larger *)
(*  state, so a pending reference resolves monotonically, and the pending  *)
(*  set of a fold does not depend on the order. (4) The fold is a monoid   *)
(*  homomorphism from row lists under append to states under union.        *)
(* ===================================================================== *)

From Stdlib Require Import List Permutation.
Import ListNotations.

(** A ledger row: its id and the ids of the rows it references. *)
Definition Row := (nat * list nat)%type.

(** The state of a ledger: a grow-only set, compared by membership. *)
Definition State := list Row.

Definition insertRow (s : State) (r : Row) : State := r :: s.

(** The fold of a list of rows: the left fold of insertRow from the empty set. *)
Definition fold (xs : list Row) : State := fold_left insertRow xs [].

(** Two states hold the same rows. *)
Definition same (s t : State) : Prop := forall r, In r s <-> In r t.

(** The union of two states. *)
Definition join (s t : State) : State := s ++ t.

Lemma fold_left_insert (xs : list Row) (s : State) : fold_left insertRow xs s = rev xs ++ s.
Proof.
  revert s. induction xs as [| x xs IH]; intro s; simpl; [reflexivity |].
  rewrite IH. unfold insertRow. rewrite <- app_assoc. reflexivity.
Qed.

Lemma mem_fold (xs : list Row) (r : Row) : In r (fold xs) <-> In r xs.
Proof.
  unfold fold. rewrite fold_left_insert, app_nil_r. symmetry. apply in_rev.
Qed.

(** Law 1: any reordering of the rows folds to the same state. *)
Theorem fold_order_free (xs ys : list Row) : Permutation xs ys -> same (fold xs) (fold ys).
Proof.
  intros h r. rewrite !mem_fold. split; apply Permutation_in; [exact h | apply Permutation_sym; exact h].
Qed.

(** Law 2: a property every appended row has, every row of the state has. *)
Theorem fold_preserves_validity (P : Row -> Prop) (xs : list Row) :
  (forall r, In r xs -> P r) -> forall r, In r (fold xs) -> P r.
Proof. intros h r hr. apply h. apply mem_fold. exact hr. Qed.

(** The ids a state holds, and the references of a state whose target row is absent. *)
Definition ids (s : State) (t : nat) : Prop := exists r, In r s /\ fst r = t.

Definition pending (s : State) (t : nat) : Prop :=
  (exists r, In r s /\ In t (snd r)) /\ ~ ids s t.

(** Law 3: a reference whose target has arrived is no longer pending in any larger state, and the pending set of
    a fold does not depend on the order of the rows. *)
Theorem pending_resolves_monotone :
  (forall (s s' : State) (t : nat), (forall r, In r s -> In r s') -> ids s t -> ~ pending s' t) /\
  (forall xs ys : list Row, Permutation xs ys -> forall t, pending (fold xs) t <-> pending (fold ys) t).
Proof.
  split.
  - intros s s' t hs [r [hr ht]] [_ hn]. apply hn. exists r. split; [apply hs; exact hr | exact ht].
  - intros xs ys h t. unfold pending, ids.
    pose proof (fold_order_free xs ys h) as hsame.
    split; intros [[r [hr htr]] hn]; (split; [exists r; split; [| exact htr] | intros [r' [hr' ht']]; apply hn; exists r'; split; [| exact ht']]).
    + apply hsame. exact hr.
    + apply hsame. exact hr'.
    + apply hsame. exact hr.
    + apply hsame. exact hr'.
Qed.

(** Law 4: the fold is a monoid homomorphism from row lists under append to states under union. *)
Theorem fold_append_join (xs ys : list Row) :
  same (fold (xs ++ ys)) (join (fold xs) (fold ys)) /\ fold [] = [].
Proof.
  split; [| reflexivity].
  intro r. unfold join. rewrite mem_fold, in_app_iff, in_app_iff, mem_fold, mem_fold. tauto.
Qed.
