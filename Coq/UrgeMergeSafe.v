(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ===================================================================== *)
(*  UMST-Formal: UrgeMergeSafe.v                                          *)
(*                                                                        *)
(*  Twin of Lean/Urge/MergeSafe.lean: federated history merge safety      *)
(*  composed directly over Memory.MergeSafe without duplicating the       *)
(*  merge-safe predicate. Zero Axiom, Parameter or Admitted.              *)
(* ===================================================================== *)

From Stdlib Require Import String Arith PeanoNat Bool.
Require Import UMSTFormal.Memory.MergeSafe UMSTFormal.UrgeAdmitKleisli.

Record HistoryObject : Type := mkHistoryObject {
  snapshot : HistorySnapshot;
  hist_theorem_id : string
}.

Definition toMemoryEntry (h : HistoryObject) : MemoryEntry :=
  mkMemoryEntry (commitId (snapshot h)) (hist_theorem_id h).

Definition historyMergeSafePred (h_A h_B : HistoryObject) : Prop :=
  mergeSafePred (toMemoryEntry h_A) (toMemoryEntry h_B).

Inductive HistoryMergeRefusal : Type :=
  | commitMismatch
  | historyTheoremMismatch.

Definition mergeHistoryAttempt (h_A h_B : HistoryObject) :
  HistoryObject + HistoryMergeRefusal :=
  if Nat.eqb (commitId (snapshot h_A)) (commitId (snapshot h_B)) then
    if String.eqb (hist_theorem_id h_A) (hist_theorem_id h_B) then
      inl h_A
    else
      inr historyTheoremMismatch
  else
    inr commitMismatch.

Theorem mergeHistoryAttempt_ok (h_A h_B : HistoryObject)
  (hid : commitId (snapshot h_A) = commitId (snapshot h_B))
  (hth : hist_theorem_id h_A = hist_theorem_id h_B) :
  mergeHistoryAttempt h_A h_B = inl h_A.
Proof.
  unfold mergeHistoryAttempt.
  apply Nat.eqb_eq in hid. rewrite hid.
  apply String.eqb_eq in hth. rewrite hth.
  reflexivity.
Qed.

Theorem mergeHistoryAttempt_commit_err (h_A h_B : HistoryObject)
  (h : commitId (snapshot h_A) <> commitId (snapshot h_B)) :
  mergeHistoryAttempt h_A h_B = inr commitMismatch.
Proof.
  unfold mergeHistoryAttempt.
  apply Nat.eqb_neq in h. rewrite h.
  reflexivity.
Qed.

Theorem mergeHistoryAttempt_theorem_err (h_A h_B : HistoryObject)
  (hid : commitId (snapshot h_A) = commitId (snapshot h_B))
  (hth : hist_theorem_id h_A <> hist_theorem_id h_B) :
  mergeHistoryAttempt h_A h_B = inr historyTheoremMismatch.
Proof.
  unfold mergeHistoryAttempt.
  apply Nat.eqb_eq in hid. rewrite hid.
  apply String.eqb_neq in hth. rewrite hth.
  reflexivity.
Qed.

Theorem historyMergeSafePred_iff (h_A h_B : HistoryObject) :
  historyMergeSafePred h_A h_B <->
    (exists h : HistoryObject, mergeHistoryAttempt h_A h_B = inl h).
Proof.
  unfold historyMergeSafePred, mergeSafePred, toMemoryEntry, mergeHistoryAttempt; simpl.
  split.
  - intros [hid hth]. exists h_A.
    apply Nat.eqb_eq in hid. rewrite hid.
    apply String.eqb_eq in hth. rewrite hth.
    reflexivity.
  - intros [h hok].
    destruct (Nat.eqb (commitId (snapshot h_A)) (commitId (snapshot h_B))) eqn:Eid;
      [| discriminate hok].
    destruct (String.eqb (hist_theorem_id h_A) (hist_theorem_id h_B)) eqn:Eth;
      [| discriminate hok].
    apply Nat.eqb_eq in Eid.
    apply String.eqb_eq in Eth.
    exact (conj Eid Eth).
Qed.

Theorem historyMergeSafe (h_A h_B : HistoryObject) (t : string)
  (h_id : commitId (snapshot h_A) = commitId (snapshot h_B))
  (h_thm : hist_theorem_id h_A = t /\ hist_theorem_id h_B = t)
  (h_reg : True) :
  historyMergeSafePred h_A h_B.
Proof.
  unfold historyMergeSafePred.
  exact (MergeSafe (toMemoryEntry h_A) (toMemoryEntry h_B) t h_id h_thm h_reg).
Qed.

Theorem historyMergeSafe_from_attempt (h_A h_B : HistoryObject)
  (h : mergeHistoryAttempt h_A h_B = inl h_A) :
  historyMergeSafePred h_A h_B.
Proof.
  apply (proj2 (historyMergeSafePred_iff h_A h_B)).
  exists h_A. exact h.
Qed.
