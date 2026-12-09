(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(**
  SupersessionDag (FORMAL-SUPERSESSION-DAG-MONOTONE):
  Exact Coq twin of Lean/SupersessionDag.lean, Agda/SupersessionDag.agda,
  and Haskell/UMST/SupersessionDag.hs.
    1. `acyclic`
    2. `monotone_on_comparable`
    3. `compensation_is_new_node`
*)

From Stdlib Require Import Arith Lia List.
Import ListNotations.

(** Non-empty directed path (Edge+) in a supersession graph. *)
Inductive Reachable {A : Type} (Edge : A -> A -> Prop) : A -> A -> Prop :=
  | R_single : forall u v, Edge u v -> Reachable Edge u v
  | R_step   : forall u v w, Edge u v -> Reachable Edge v w -> Reachable Edge u w.

Lemma reachable_rank_lt {A : Type} (Edge : A -> A -> Prop) (rank : A -> nat)
  (Hinc : forall u v, Edge u v -> rank u < rank v) :
  forall u v, Reachable Edge u v -> rank u < rank v.
Proof.
  intros u v H. induction H as [u v He | u v w He _ IH].
  - exact (Hinc u v He).
  - pose proof (Hinc u v He). lia.
Qed.

(** 1. `supersession_dag.acyclic` *)
Theorem acyclic {A : Type} (Edge : A -> A -> Prop) (rank : A -> nat)
  (Hinc : forall u v, Edge u v -> rank u < rank v) (u : A) :
  ~ Reachable Edge u u.
Proof.
  intro H.
  pose proof (reachable_rank_lt Edge rank Hinc u u H).
  lia.
Qed.

(** Partial UCRS stamp: comparable iff on the same UCRS node. *)
Record PartialStamp : Type := mkPartialStamp {
  ps_node : nat;
  ps_seq  : nat;
}.

Definition Comparable (s1 s2 : PartialStamp) : Prop :=
  ps_node s1 = ps_node s2.

Definition StampLe (s1 s2 : PartialStamp) : Prop :=
  ps_node s1 = ps_node s2 /\ ps_seq s1 <= ps_seq s2.

(** 2. `supersession_dag.monotone_on_comparable` *)
Theorem monotone_on_comparable {A : Type} (Edge : A -> A -> Prop) (st : A -> PartialStamp)
  (Hmono : forall u v, Edge u v -> Comparable (st u) (st v) -> StampLe (st u) (st v))
  (u v w : A)
  (Huv : Edge u v) (Hvw : Edge v w)
  (Hc1 : Comparable (st u) (st v)) (Hc2 : Comparable (st v) (st w)) :
  StampLe (st u) (st v) /\ StampLe (st v) (st w) /\ StampLe (st u) (st w).
Proof.
  pose proof (Hmono u v Huv Hc1) as [Hn1 Hs1].
  pose proof (Hmono v w Hvw Hc2) as [Hn2 Hs2].
  split; [split; assumption |].
  split; [split; assumption |].
  split; [exact (eq_trans Hn1 Hn2) | lia].
Qed.

Fixpoint max_id (xs : list nat) : nat :=
  match xs with
  | [] => 0
  | x :: rest => Nat.max x (max_id rest)
  end.

Lemma in_le_max_id (x : nat) (xs : list nat) : In x xs -> x <= max_id xs.
Proof.
  induction xs as [| y ys IH]; simpl; intros H.
  - contradiction.
  - destruct H as [-> | Hrest].
    + apply Nat.le_max_l.
    + specialize (IH Hrest). lia.
Qed.

Definition compensation_node_id (existing : list nat) : nat :=
  S (max_id existing).

(** 3. `supersession_dag.compensation_is_new_node` *)
Theorem compensation_is_new_node (existing : list nat) :
  ~ In (compensation_node_id existing) existing /\
  forall x, In x existing -> x < compensation_node_id existing.
Proof.
  assert (Hgt : forall x, In x existing -> x < compensation_node_id existing).
  { intros x Hx. unfold compensation_node_id.
    pose proof (in_le_max_id x existing Hx). lia. }
  split.
  - intro Hin. specialize (Hgt _ Hin). lia.
  - exact Hgt.
Qed.
