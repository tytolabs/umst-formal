(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ===================================================================== *)
(*  UMST-Formal: UnfoldLaxDiscretisation.v                                *)
(*                                                                        *)
(*  Twin of Lean/UnfoldLaxDiscretisation.lean: costed lax discretisation  *)
(*  functor D_h with approximation error, Landauer floor, measured energy *)
(*  and information grades (laws L4, L5, and F9 order-free ledger).       *)
(*  Zero unproved obligations.                                            *)
(* ===================================================================== *)

From Stdlib Require Import Reals Lra.

Open Scope R_scope.

Record DiscretisationGrade := mkGrade {
  approxErr : R;
  landauerFloor : R;
  measuredEnergy : R;
  infoBits : R
}.

Definition HonestGrade (g : DiscretisationGrade) : Prop :=
  0 <= approxErr g /\
  0 <= landauerFloor g /\
  0 <= infoBits g /\
  landauerFloor g <= measuredEnergy g.

Definition composeGrade (g1 g2 : DiscretisationGrade) (defect : R) : DiscretisationGrade :=
  mkGrade
    (approxErr g1 + approxErr g2 + defect)
    (landauerFloor g1 + landauerFloor g2)
    (measuredEnergy g1 + measuredEnergy g2)
    (infoBits g1 + infoBits g2).

Definition addGrade (g1 g2 : DiscretisationGrade) : DiscretisationGrade :=
  composeGrade g1 g2 0.

Theorem lax_compose_assoc (g1 g2 g3 : DiscretisationGrade) (d1 d2 : R) :
  composeGrade (composeGrade g1 g2 d1) g3 d2 =
  composeGrade g1 (composeGrade g2 g3 d2) d1.
Proof.
  destruct g1, g2, g3. unfold composeGrade. simpl.
  f_equal; ring.
Qed.

Theorem lax_grade_honest_compose (g1 g2 : DiscretisationGrade) (d : R) :
  HonestGrade g1 -> HonestGrade g2 -> 0 <= d ->
  HonestGrade (composeGrade g1 g2 d).
Proof.
  intros [he1 [hf1 [hi1 hs1]]] [he2 [hf2 [hi2 hs2]]] hd.
  unfold HonestGrade, composeGrade. simpl.
  repeat split; lra.
Qed.

Theorem lax_defect_bound (g1 g2 : DiscretisationGrade) (d tol1 tol2 tol_d : R) :
  approxErr g1 <= tol1 ->
  approxErr g2 <= tol2 ->
  d <= tol_d ->
  approxErr (composeGrade g1 g2 d) <= tol1 + tol2 + tol_d.
Proof.
  intros h1 h2 hd. unfold composeGrade. simpl. lra.
Qed.

Theorem refinement_commutes_within_tolerance (y_true y_h y_half eps_h eps_half : R) :
  Rabs (y_h - y_true) <= eps_h ->
  Rabs (y_half - y_true) <= eps_half ->
  Rabs (y_h - y_half) <= eps_h + eps_half.
Proof.
  intros h1 h2.
  replace (y_h - y_half) with ((y_h - y_true) + (y_true - y_half)) by ring.
  eapply Rle_trans; [apply Rabs_triang |].
  rewrite (Rabs_minus_sym y_true y_half). lra.
Qed.

Theorem discretised_selection_descends (F_src F_tgt : R) (g : DiscretisationGrade) :
  HonestGrade g ->
  F_tgt + measuredEnergy g + approxErr g < F_src ->
  F_tgt < F_src.
Proof.
  intros [herr [hfl [_ hhon]]] hwin.
  lra.
Qed.

Theorem event_ledger_order_free (g1 g2 : DiscretisationGrade) :
  addGrade g1 g2 = addGrade g2 g1.
Proof.
  destruct g1, g2. unfold addGrade, composeGrade. simpl.
  f_equal; ring.
Qed.
