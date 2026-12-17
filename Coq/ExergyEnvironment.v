(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import QArith Lqa.

Open Scope Q_scope.

(** Exergy Relative to an Environment Object (FORMAL-EXERGY-RELATIVE-TO-ENVIRONMENT):
    Coq twin of Lean/ExergyEnvironment.lean across laws S1–S7. *)

Definition exergy (psi psi_eq : Q) : Q := psi - psi_eq.
Definition net_work (work_out cost_in : Q) : Q := work_out - cost_in.

(** 1. exergy.nonneg_and_zero_at_eq *)
Theorem nonneg_and_zero_at_eq :
  forall psi psi_eq : Q,
    psi_eq <= psi ->
    0 <= exergy psi psi_eq /\ exergy psi_eq psi_eq == 0.
Proof.
  intros psi psi_eq Hge. unfold exergy. split; lra.
Qed.

(** 2. exergy.net_work_bound *)
Theorem net_work_bound :
  forall psi psi_eq work_out cost_in landauer measure_fb : Q,
    work_out <= exergy psi psi_eq ->
    0 <= landauer ->
    0 <= measure_fb ->
    landauer + measure_fb <= cost_in ->
    net_work work_out cost_in <= exergy psi psi_eq.
Proof.
  intros psi psi_eq work_out cost_in landauer measure_fb Hw Hl Hm Hc.
  unfold net_work, exergy in *. lra.
Qed.

(** 3. exergy.additive_over_tensor *)
Theorem additive_over_tensor :
  forall psi1 psi2 psi_eq1 psi_eq2 : Q,
    exergy (psi1 + psi2) (psi_eq1 + psi_eq2) ==
      exergy psi1 psi_eq1 + exergy psi2 psi_eq2.
Proof.
  intros psi1 psi2 psi_eq1 psi_eq2. unfold exergy. ring.
Qed.

(** 4. exergy.store_positive_metastable *)
Theorem store_positive_metastable :
  forall psi psi_eq : Q,
    psi_eq < psi ->
    0 < exergy psi psi_eq.
Proof.
  intros psi psi_eq Hmeta. unfold exergy. lra.
Qed.

(** 5. exergy.composition_preserves_bound *)
Theorem composition_preserves_bound :
  forall w1 c1 e1 w2 c2 e2 : Q,
    net_work w1 c1 <= e1 ->
    net_work w2 c2 <= e2 ->
    net_work (w1 + w2) (c1 + c2) <= e1 + e2.
Proof.
  intros w1 c1 e1 w2 c2 e2 Hb1 Hb2. unfold net_work in *. lra.
Qed.

(** 6. exergy.environment_relative_shift *)
Theorem environment_relative_shift :
  forall psi psi_eq1 psi_eq2 : Q,
    exergy psi psi_eq2 == exergy psi psi_eq1 + (psi_eq1 - psi_eq2).
Proof.
  intros psi psi_eq1 psi_eq2. unfold exergy. ring.
Qed.

(** 7. exergy.szilard_bit_bound *)
Theorem szilard_bit_bound :
  forall kTln2 work_out cost_in : Q,
    0 <= kTln2 ->
    work_out <= kTln2 ->
    0 <= cost_in ->
    net_work work_out cost_in <= kTln2.
Proof.
  intros kTln2 work_out cost_in Hkt Hw Hc. unfold net_work. lra.
Qed.
