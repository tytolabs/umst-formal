(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)

(* ===================================================================== *)
(*  UMST-Formal: UrgeGateBeforeSync.v                                    *)
(*                                                                        *)
(*  Constructive Coq twin of Lean/UrgeGateBeforeSync.lean (all 14 items).*)
(* ===================================================================== *)

From Stdlib Require Import Bool PeanoNat Lia.

Record MemoryEntry := mkMemoryEntry {
  me_memory_id  : nat;
  me_theorem_id : nat;
}.

Record HistorySyncTick := mkHistorySyncTick {
  hst_prior_head   : nat;
  hst_post_head    : nat;
  hst_prior_prov   : nat;
  hst_post_prov    : nat;
  hst_local_entry  : MemoryEntry;
  hst_remote_entry : MemoryEntry;
}.

(* Predicate 1: tickGateAdmissible *)
Definition tickGateAdmissible (h : HistorySyncTick) : Prop :=
  hst_prior_head h <= hst_post_head h.

Definition gateCheckBeforeSync (h : HistorySyncTick) : bool :=
  Nat.leb (hst_prior_head h) (hst_post_head h).

Theorem gateCheckBeforeSync_sound (h : HistorySyncTick) (hg : gateCheckBeforeSync h = true) :
  tickGateAdmissible h.
Proof. unfold gateCheckBeforeSync, tickGateAdmissible in *. apply Nat.leb_le. exact hg. Qed.

Theorem gateCheckBeforeSync_complete (h : HistorySyncTick) (hg : tickGateAdmissible h) :
  gateCheckBeforeSync h = true.
Proof. unfold gateCheckBeforeSync, tickGateAdmissible in *. apply Nat.leb_le. exact hg. Qed.

Theorem gateCheckBeforeSync_iff (h : HistorySyncTick) :
  gateCheckBeforeSync h = true <-> tickGateAdmissible h.
Proof. split; [apply gateCheckBeforeSync_sound | apply gateCheckBeforeSync_complete]. Qed.

(* Predicate 2: mergeSafeTick *)
Definition mergeSafeTick (h : HistorySyncTick) : Prop :=
  me_memory_id (hst_local_entry h) = me_memory_id (hst_remote_entry h) /\
  me_theorem_id (hst_local_entry h) = me_theorem_id (hst_remote_entry h).

Theorem mergeSafeTick_intro (h : HistorySyncTick)
    (hid : me_memory_id (hst_local_entry h) = me_memory_id (hst_remote_entry h))
    (hth : me_theorem_id (hst_local_entry h) = me_theorem_id (hst_remote_entry h)) :
  mergeSafeTick h.
Proof. split; assumption. Qed.

Theorem mergeSafeTick_from_mergeSafe (h : HistorySyncTick) (t : nat)
    (h_id : me_memory_id (hst_local_entry h) = me_memory_id (hst_remote_entry h))
    (h_thm : me_theorem_id (hst_local_entry h) = t /\ me_theorem_id (hst_remote_entry h) = t) :
  mergeSafeTick h.
Proof.
  destruct h_thm as [H1 H2].
  split; [exact h_id | rewrite H1, H2; reflexivity].
Qed.

(* Predicate 3: excitementPreservesProvenance *)
Definition excitementPreservesProvenance (h : HistorySyncTick) : Prop :=
  hst_prior_prov h = hst_post_prov h.

(* Predicate 4: admit *)
Definition admit (h : HistorySyncTick) : Prop :=
  gateCheckBeforeSync h = true /\ mergeSafeTick h /\ excitementPreservesProvenance h.

Theorem admit_intro (h : HistorySyncTick)
    (hg : gateCheckBeforeSync h = true) (hm : mergeSafeTick h)
    (hp : excitementPreservesProvenance h) :
  admit h.
Proof. split; [assumption | split; assumption]. Qed.

Theorem admit_gate (h : HistorySyncTick) (ha : admit h) :
  gateCheckBeforeSync h = true.
Proof. destruct ha as [Hg _]. exact Hg. Qed.

Theorem admit_mergeSafe (h : HistorySyncTick) (ha : admit h) :
  mergeSafeTick h.
Proof. destruct ha as [_ [Hm _]]. exact Hm. Qed.

Theorem admit_excitementPreservesProvenance (h : HistorySyncTick) (ha : admit h) :
  excitementPreservesProvenance h.
Proof. destruct ha as [_ [_ Hp]]. exact Hp. Qed.

Theorem admit_decomposed (h : HistorySyncTick) (hg : tickGateAdmissible h)
    (hm : mergeSafeTick h) (hp : excitementPreservesProvenance h) :
  admit h.
Proof. apply admit_intro; [apply gateCheckBeforeSync_complete; exact hg | exact hm | exact hp]. Qed.
