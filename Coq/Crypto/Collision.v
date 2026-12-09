(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* UMST — Coq twin of Lean/Crypto/Collision.lean (FORMAL-CRYPTO-NO-VACUOUS-STATEMENT; DRAFT on wip/pq-fable).
   crypto.collision.exists_of_card_lt: a map from [0, m) into [0, k) with k < m has a collision, over finite
   enumerations (the Lean statement over Fintype carriers after Fintype.equivFin). Constructive: the collision is
   found by a boolean search whose failure would make the map injective, contradicting NoDup_incl_length. *)
From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
Require Import UMSTFormal.Crypto.CryptoHypothesis.

Record Scheme := mkScheme { h : nat -> nat; hyp : HypothesisRecord }.

(* crypto.collision.from_hypothesis *)
Definition SHA3Resistance (S : Scheme) : HypothesisRecord := hyp S.

Definition coll_pairs (f : nat -> nat) (m : nat) : list (nat * nat) :=
  filter (fun p => negb (fst p =? snd p) && (f (fst p) =? f (snd p))) (list_prod (seq 0 m) (seq 0 m)).

Lemma coll_pairs_sound (f : nat -> nat) (m : nat) (p : nat * nat) :
  In p (coll_pairs f m) -> fst p < m /\ snd p < m /\ fst p <> snd p /\ f (fst p) = f (snd p).
Proof.
  destruct p as [i j]. unfold coll_pairs. rewrite filter_In, in_prod_iff, !in_seq. simpl.
  intros [[Hi Hj] Hb]. apply andb_true_iff in Hb as [Hn He].
  apply negb_true_iff, Nat.eqb_neq in Hn. apply Nat.eqb_eq in He. lia.
Qed.

(* Local list lemmas, so the file builds alike under Coq 8.18 and Rocq 9.1 (whose length lemma names differ). *)
Lemma nodup_map_inj (f : nat -> nat) (l : list nat) :
  NoDup l -> (forall x y, In x l -> In y l -> f x = f y -> x = y) -> NoDup (map f l).
Proof.
  induction 1 as [|a l Ha Hnd IH]; intros Hinj; simpl; constructor.
  - intros Hin. apply in_map_iff in Hin as [x [Hfx Hx]].
    assert (x = a) by (apply Hinj; [right; exact Hx | left; reflexivity | exact Hfx]). subst. contradiction.
  - apply IH. intros x y Hx Hy. apply Hinj; right; assumption.
Qed.

Lemma len_map (f : nat -> nat) (l : list nat) : length (map f l) = length l.
Proof. induction l; simpl; congruence. Qed.

Lemma len_seq (n s : nat) : length (seq s n) = n.
Proof. revert s; induction n; intros s; simpl; [reflexivity | rewrite IHn; reflexivity]. Qed.

Lemma no_pairs_injective (f : nat -> nat) (m : nat) :
  coll_pairs f m = [] -> forall x y, In x (seq 0 m) -> In y (seq 0 m) -> f x = f y -> x = y.
Proof.
  intros Hnil x y Hx Hy Hf. destruct (Nat.eq_dec x y) as [->|Hne]; [reflexivity|].
  exfalso. assert (Hin : In (x, y) (coll_pairs f m)).
  { unfold coll_pairs. rewrite filter_In, in_prod_iff. split; [tauto|].
    simpl. apply andb_true_iff. split.
    - apply negb_true_iff, Nat.eqb_neq. exact Hne.
    - apply Nat.eqb_eq. exact Hf. }
  rewrite Hnil in Hin. contradiction.
Qed.

(* crypto.collision.exists_of_card_lt *)
Theorem collision_exists_of_card_lt (f : nat -> nat) (m k : nat) :
  k < m -> (forall i, i < m -> f i < k) ->
  exists i j, i < m /\ j < m /\ i <> j /\ f i = f j.
Proof.
  intros Hkm Hrange.
  destruct (coll_pairs f m) as [|p rest] eqn:Hc.
  - exfalso.
    assert (Hnd : NoDup (map f (seq 0 m))).
    { apply nodup_map_inj; [apply seq_NoDup | apply no_pairs_injective; exact Hc]. }
    assert (Hincl : incl (map f (seq 0 m)) (seq 0 k)).
    { intros y Hy. apply in_map_iff in Hy as [x [<- Hx]]. apply in_seq in Hx. apply in_seq. specialize (Hrange x). lia. }
    pose proof (NoDup_incl_length Hnd Hincl) as Hlen.
    rewrite len_map, !len_seq in Hlen. lia.
  - destruct (coll_pairs_sound f m p) as [Hi [Hj [Hne He]]]; [rewrite Hc; left; reflexivity|].
    exists (fst p), (snd p). tauto.
Qed.
