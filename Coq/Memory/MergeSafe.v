(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ===================================================================== *)
(*  UMST-Formal: Memory/MergeSafe.v                                       *)
(*                                                                        *)
(*  Twin of Lean/Memory/MergeSafe.lean: federated merge-safety predicate  *)
(*  (equal canonical content id and equal theorem id) and total pure      *)
(*  merge with typed refusals on content-id and theorem-id mismatch.      *)
(*  Zero Axiom, Parameter or Admitted.                                    *)
(* ===================================================================== *)

From Stdlib Require Import String Arith PeanoNat Bool.

Record MemoryEntry : Type := mkMemoryEntry {
  memory_id : nat;
  theorem_id : string
}.

(** Merge-safe predicate: equal content id and equal theorem binding. *)
Definition mergeSafePred (e_A e_B : MemoryEntry) : Prop :=
  memory_id e_A = memory_id e_B /\ theorem_id e_A = theorem_id e_B.

Theorem mergeSafePred_intro (e_A e_B : MemoryEntry)
  (hid : memory_id e_A = memory_id e_B)
  (hth : theorem_id e_A = theorem_id e_B) :
  mergeSafePred e_A e_B.
Proof.
  exact (conj hid hth).
Qed.

Theorem MergeSafe (e_A e_B : MemoryEntry) (t : string)
  (h_id : memory_id e_A = memory_id e_B)
  (h_thm : theorem_id e_A = t /\ theorem_id e_B = t)
  (_h_reg : True) :
  mergeSafePred e_A e_B.
Proof.
  destruct h_thm as [hA hB].
  apply mergeSafePred_intro.
  - exact h_id.
  - rewrite hA, hB. reflexivity.
Qed.

Inductive MergeRefusal : Type :=
  | contentIdMismatch
  | theoremIdMismatch.

Definition mergeEntries (e_A e_B : MemoryEntry) : MemoryEntry + MergeRefusal :=
  if Nat.eqb (memory_id e_A) (memory_id e_B) then
    if String.eqb (theorem_id e_A) (theorem_id e_B) then
      inl e_A
    else
      inr theoremIdMismatch
  else
    inr contentIdMismatch.

Theorem merge_ok (e_A e_B : MemoryEntry)
  (hid : memory_id e_A = memory_id e_B)
  (hth : theorem_id e_A = theorem_id e_B) :
  mergeEntries e_A e_B = inl e_A.
Proof.
  unfold mergeEntries.
  apply Nat.eqb_eq in hid. rewrite hid.
  apply String.eqb_eq in hth. rewrite hth.
  reflexivity.
Qed.

Theorem merge_refuses_content_mismatch (e_A e_B : MemoryEntry)
  (hid : memory_id e_A <> memory_id e_B) :
  mergeEntries e_A e_B = inr contentIdMismatch.
Proof.
  unfold mergeEntries.
  apply Nat.eqb_neq in hid. rewrite hid.
  reflexivity.
Qed.

Theorem merge_refuses_theorem_mismatch (e_A e_B : MemoryEntry)
  (hid : memory_id e_A = memory_id e_B)
  (hth : theorem_id e_A <> theorem_id e_B) :
  mergeEntries e_A e_B = inr theoremIdMismatch.
Proof.
  unfold mergeEntries.
  apply Nat.eqb_eq in hid. rewrite hid.
  apply String.eqb_neq in hth. rewrite hth.
  reflexivity.
Qed.

Theorem mergeSafePred_iff (e_A e_B : MemoryEntry) :
  mergeSafePred e_A e_B <-> (exists e : MemoryEntry, mergeEntries e_A e_B = inl e).
Proof.
  unfold mergeSafePred, mergeEntries.
  split.
  - intros [hid hth]. exists e_A.
    apply Nat.eqb_eq in hid. rewrite hid.
    apply String.eqb_eq in hth. rewrite hth.
    reflexivity.
  - intros [e hok].
    destruct (Nat.eqb (memory_id e_A) (memory_id e_B)) eqn:Eid; [| discriminate hok].
    destruct (String.eqb (theorem_id e_A) (theorem_id e_B)) eqn:Eth; [| discriminate hok].
    apply Nat.eqb_eq in Eid.
    apply String.eqb_eq in Eth.
    exact (conj Eid Eth).
Qed.
