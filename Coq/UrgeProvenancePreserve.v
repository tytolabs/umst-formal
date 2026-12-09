(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: MIT *)
(* ===================================================================== *)
(*  UMST-Formal: UrgeProvenancePreserve.v                                 *)
(*                                                                        *)
(*  Twin of Lean/Urge/ProvenancePreserve.lean: provenance is a stamp      *)
(*  chain, an admitted DAG commit and a Landauer witness. The witness is  *)
(*  a typed value, never True: Genesis (no move yet, carrying no          *)
(*  proposition) or Moved t h, a move t with the proof h that its         *)
(*  erasure is an instance of the erase case of the one predicate         *)
(*  SecondLaw. A move preserves provenance when the post chain extends    *)
(*  the prior chain by the prior commit, the DAG endpoints align with     *)
(*  the move and the post witness is the move's witness. A witness that   *)
(*  records a move prices it: work >= T H(erased); for a uniform bit      *)
(*  T ln 2 <= W (Process.landauerBound), k_B T ln 2 <= k_B W              *)
(*  (CostOfInformation.bitErasure_cost) and, with ln 2 >= ln2Lower,       *)
(*  k_B T ln2Lower <= k_B W (the enclosure of UnfoldTermination.v, here   *)
(*  over the reals). Zero Axiom, Parameter or Admitted.                   *)
(* ===================================================================== *)

From Stdlib Require Import List Reals Lra QArith Qreals.
Import ListNotations.
Require Import UMSTFormal.Process UMSTFormal.CostOfInformation UMSTFormal.UrgeAdmitKleisli.
Require UMSTFormal.UnfoldTermination.

Open Scope R_scope.

(** The Landauer witness: Genesis (no move yet, carrying no proposition) or Moved t h, the move t with the proof h
    that it is admissible under the erase case of the one second law. *)
Inductive LandauerWitness : Type :=
  | Genesis : LandauerWitness
  | Moved : forall t : HistoryTransition, admissibleHistoryTransition t -> LandauerWitness.

(** The move a witness records: none at genesis. *)
Definition witnessMove (w : LandauerWitness) : option HistoryTransition :=
  match w with
  | Genesis => None
  | Moved t _ => Some t
  end.

(** Typed provenance: stamp chain, admitted DAG commit and Landauer witness. *)
Record Provenance : Type := mkProvenance {
  ucrsChain : list nat;
  dagCommit : nat;
  landauerWitness : LandauerWitness
}.

(** Empty provenance at a genesis commit: no stamps, no move witnessed. *)
Definition genesisProvenance (c : nat) : Provenance := mkProvenance [] c Genesis.

(** Preservation: the post extends the stamp chain, aligns the DAG endpoints and carries the move's witness. *)
Definition preserves (t : HistoryTransition) (prior post : Provenance) : Prop :=
  dagCommit prior = commitId (htPrior t) /\
  dagCommit post = commitId (htPost t) /\
  ucrsChain post = ucrsChain prior ++ [dagCommit prior] /\
  exists hSL : admissibleHistoryTransition t, landauerWitness post = Moved t hSL.

Theorem preserves_chain_append (t : HistoryTransition) (prior post : Provenance) :
  preserves t prior post -> ucrsChain post = ucrsChain prior ++ [dagCommit prior].
Proof. intros [_ [_ [h _]]]. exact h. Qed.

(** A move that preserves provenance leaves a held witness: the moved witness of that move. *)
Theorem preserves_witness_retained (t : HistoryTransition) (prior post : Provenance) :
  preserves t prior post -> exists hSL : admissibleHistoryTransition t, landauerWitness post = Moved t hSL.
Proof. intros [_ [_ [_ h]]]. exact h. Qed.

(** The witness is the second law: a witness that records a move carries that move's erase instance. *)
Theorem witness_is_second_law (w : LandauerWitness) (t : HistoryTransition) :
  witnessMove w = Some t -> SecondLaw (erase (htErasure t)) (erasure (htErased t)).
Proof.
  destruct w as [| t' h]; simpl; intro e; [discriminate |].
  injection e as e. subst t'. exact h.
Qed.

(** The witness prices the erasure: work >= T H(erased); for a uniform bit T ln 2 <= W, k_B T ln 2 <= k_B W and,
    with ln 2 >= ln2Lower, k_B T ln2Lower <= k_B W. *)
Theorem witness_prices_erasure (w : LandauerWitness) (t : HistoryTransition) :
  witnessMove w = Some t ->
  shannon2 (htErased t) * bathTemp (erasureBath (htErasure t)) <= work (htErasure t) /\
  (htErased t = uniform2 ->
    bathTemp (erasureBath (htErasure t)) * ln 2 <= work (htErasure t) /\
    kB * bathTemp (erasureBath (htErasure t)) * ln 2 <= kB * work (htErasure t) /\
    (Q2R UnfoldTermination.ln2Lower <= ln 2 ->
      kB * bathTemp (erasureBath (htErasure t)) * Q2R UnfoldTermination.ln2Lower <= kB * work (htErasure t))).
Proof.
  intro hw. pose proof (witness_is_second_law w t hw) as hSL.
  pose proof (proj1 (admissibleHistoryTransition_iff t) hSL) as hc.
  set (b := erasureBath (htErasure t)) in *. set (W := work (htErasure t)) in *.
  pose proof (bathTemp_pos b) as hT. pose proof kB_pos as hk.
  assert (hTH : shannon2 (htErased t) * bathTemp b <= W).
  { apply Rmult_le_compat_r with (r := bathTemp b) in hc; [| lra].
    unfold Rdiv in hc. rewrite Rmult_assoc, Rinv_l, Rmult_1_r in hc by lra. exact hc. }
  split; [exact hTH | intro hu].
  assert (hL : bathTemp b * ln 2 <= W).
  { apply (landauerBound (htErasure t)). rewrite <- hu. exact hSL. }
  assert (hn : (0 < 2 ^ 1)%nat) by (simpl; auto with arith).
  assert (hbit : SecondLaw (erase (mkErasure b W)) (transformation (uniformN (2 ^ 1) hn) (diracN (2 ^ 1 - 1)))).
  { unfold SecondLaw. cbn [work erasureBath]. rewrite shannon_uniformN, shannon_diracN.
    rewrite hu, shannon2_uniform2 in hc.
    replace (INR (2 ^ 1)) with 2 by (simpl; ring). lra. }
  pose proof (bitErasure_cost b W 1 hn hbit) as hsi. simpl INR in hsi.
  split; [exact hL |]. split; [lra |].
  intro hl.
  assert (hkT : 0 < kB * bathTemp b) by (apply Rmult_lt_0_compat; lra).
  apply Rle_trans with (kB * bathTemp b * ln 2); [| lra].
  apply Rmult_le_compat_l; [lra | exact hl].
Qed.

(** The provenance after an admitted move: the stamp chain extended by the prior commit, the DAG at the move's
    target, and the move's witness, built only from the move's second-law proof. *)
Definition postProvenance (t : HistoryTransition) (prior : Provenance) (hSL : admissibleHistoryTransition t)
  : Provenance :=
  mkProvenance (ucrsChain prior ++ [dagCommit prior]) (commitId (htPost t)) (Moved t hSL).

(** An admissible move from the prior's commit preserves provenance; its second-law proof is the witness. *)
Theorem postProvenance_preserves (t : HistoryTransition) (prior : Provenance) (hSL : admissibleHistoryTransition t) :
  dagCommit prior = commitId (htPrior t) -> preserves t prior (postProvenance t prior hSL).
Proof.
  intro hPrior. unfold preserves, postProvenance. simpl.
  split; [exact hPrior |]. split; [reflexivity |]. split; [reflexivity |].
  exists hSL. reflexivity.
Qed.

(** The main theorems rest on no axiom, parameter or admitted lemma. *)
Print Assumptions witness_is_second_law.
Print Assumptions witness_prices_erasure.
Print Assumptions postProvenance_preserves.
Print Assumptions preserves_witness_retained.
Print Assumptions preserves_chain_append.
