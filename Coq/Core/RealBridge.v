(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ===================================================================== *)
(*  UMST-Formal: Core/RealBridge.v                                        *)
(*                                                                        *)
(*  Twin of Lean/Core/RealBridge.lean: generic rational-to-real transfer  *)
(*  of transition, erase, and measureFeedback certificates into SecondLaw.*)
(*  Zero unproved obligations.                                            *)
(* ===================================================================== *)

From Stdlib Require Import Reals QArith Qabs Qreals Lra.
Require Import UMSTFormal.Core.Gate.
Require Import UMSTFormal.Process.

Open Scope R_scope.

Definition toRealDensity (d : Q) : R := Q2R d.
Definition toRealFreeEnergy (f : Q) : R := Q2R f.

Lemma Q2R_abs_eq (q : Q) : Q2R (Qabs q) = Rabs (Q2R q).
Proof.
  destruct (Qlt_le_dec q 0) as [hq | hq].
  - rewrite Qabs_neg by (apply Qlt_le_weak; exact hq).
    rewrite Q2R_opp, Rabs_left; [reflexivity |].
    replace 0 with (Q2R 0) by (unfold Q2R; simpl; lra).
    apply Qlt_Rlt; exact hq.
  - rewrite Qabs_pos by exact hq.
    rewrite Rabs_pos_eq; [reflexivity |].
    replace 0 with (Q2R 0) by (unfold Q2R; simpl; lra).
    apply Qle_Rle; exact hq.
Qed.

(** Order embedding of rational mass and free-energy admissibility into real CoreAdmissible. *)
Theorem coreAdmissible_iff_secondLaw_generic (d_old f_old d_new f_new delta_q : Q) :
  (Qle (Qabs (Qminus d_new d_old)) delta_q /\ Qle f_new f_old) <->
  (Rabs (Q2R d_new - Q2R d_old) <= Q2R delta_q /\ Q2R f_new <= Q2R f_old).
Proof.
  split; intros [hm hd].
  - split.
    + rewrite <- Q2R_minus, <- Q2R_abs_eq. apply Qle_Rle. exact hm.
    + apply Qle_Rle. exact hd.
  - split.
    + apply Rle_Qle. rewrite Q2R_abs_eq, Q2R_minus. exact hm.
    + apply Rle_Qle. exact hd.
Qed.

(** Any admissible rational candidate transfers to a real SecondLaw transition. *)
Theorem cand_secondLaw_generic (d_old f_old d_new f_new delta_q : Q) :
  Qle (Qabs (Qminus d_new d_old)) delta_q ->
  Qle f_new f_old ->
  Rabs (Q2R d_new - Q2R d_old) <= Q2R delta_q /\ Q2R f_new <= Q2R f_old.
Proof.
  intros hm hd.
  apply (proj1 (coreAdmissible_iff_secondLaw_generic d_old f_old d_new f_new delta_q)).
  split; assumption.
Qed.

(** Rational erase-case soundness: W >= bits * T * ln2_hi certifies bits * ln 2 <= W / T. *)
Theorem erase_cert_sound (T W bits ln2_val ln2_hi : R) :
  0 < T ->
  0 <= bits ->
  ln2_val <= ln2_hi ->
  bits * T * ln2_hi <= W ->
  bits * ln2_val <= W / T.
Proof.
  intros hT hbits hln hcert.
  assert (h1 : bits * T * ln2_val <= bits * T * ln2_hi).
  { apply Rmult_le_compat_l; [apply Rmult_le_pos; lra | exact hln]. }
  assert (h2 : bits * T * ln2_val <= W) by lra.
  apply Rmult_le_reg_r with (r := T); [exact hT |].
  assert (hT0 : T <> 0) by lra.
  replace (W / T * T) with W by (field; exact hT0).
  nra.
Qed.

(** Rational erase-case refutation: W < bits * T * ln2_lo refutes bits * ln 2 <= W / T. *)
Theorem erase_cert_refutes (T W bits ln2_val ln2_lo : R) :
  0 < T ->
  0 < bits ->
  ln2_lo <= ln2_val ->
  W < bits * T * ln2_lo ->
  ~ (bits * ln2_val <= W / T).
Proof.
  intros hT hbits hln href hsl.
  assert (hT0 : T <> 0) by lra.
  apply Rmult_le_compat_r with (r := T) in hsl; [| lra].
  replace (W / T * T) with W in hsl by (field; exact hT0).
  assert (h1 : bits * T * ln2_lo <= bits * T * ln2_val).
  { apply Rmult_le_compat_l; [apply Rmult_le_pos; lra | exact hln]. }
  nra.
Qed.

(** Joint free energy cast compatibility between Q and R. *)
Theorem jointFreeEnergy_toReal (U T S I : Q) :
  Q2R (Qminus (Qminus U (Qmult T S)) (Qmult (Qmult 1 T) I)) =
  Q2R U - Q2R T * Q2R S - 1 * Q2R T * Q2R I.
Proof.
  rewrite !Q2R_minus, !Q2R_mult.
  replace (Q2R 1) with 1 by (unfold Q2R; simpl; lra).
  ring.
Qed.

(** Rational measureFeedback bridge: enclosing I from below transfers the feedback certificate. *)
Theorem feedback_cert_sound (T extWork dF I_lo I_true : R) :
  0 < T ->
  I_lo <= I_true ->
  extWork <= - dF + kB * T * I_lo ->
  extWork <= - dF + kB * T * I_true.
Proof.
  intros hT hI hcert.
  pose proof kB_pos as hk.
  assert (hmul : kB * T * I_lo <= kB * T * I_true).
  { apply Rmult_le_compat_l; [apply Rmult_le_pos; lra | exact hI]. }
  lra.
Qed.
