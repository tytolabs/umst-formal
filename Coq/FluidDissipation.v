(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import QArith Lqa.
Open Scope Q_scope.

Definition newtonian_phi (mu d : Q) : Q := mu * d * d.
Definition herschel_bulkley_phi (tauY k gamma : Q) : Q := tauY * gamma + k * gamma * gamma.

Lemma q_sq_nonneg_fd (x : Q) : 0 <= x * x.
Proof.
  destruct (Qlt_le_dec x 0).
  - assert (H : 0 <= (- x) * (- x)) by (apply Qmult_le_0_compat; lra).
    assert (Heq : (- x) * (- x) == x * x) by ring. lra.
  - apply Qmult_le_0_compat; assumption.
Qed.

Theorem newtonian_phi_nonneg (mu d : Q) (hMu : 0 <= mu) :
    0 <= newtonian_phi mu d /\ newtonian_phi mu 0 == 0.
Proof.
  unfold newtonian_phi. split.
  - assert (Hsq : 0 <= d * d) by apply q_sq_nonneg_fd.
    assert (H1 : 0 <= mu * (d * d)) by (apply Qmult_le_0_compat; assumption).
    assert (Heq : mu * d * d == mu * (d * d)) by ring. lra.
  - ring.
Qed.

Theorem herschel_bulkley_nonneg (tauY k gamma : Q)
    (hTau : 0 <= tauY) (hK : 0 <= k) (hG : 0 <= gamma) :
    0 <= herschel_bulkley_phi tauY k gamma /\ herschel_bulkley_phi tauY k 0 == 0.
Proof.
  unfold herschel_bulkley_phi. split.
  - assert (H1 : 0 <= tauY * gamma) by (apply Qmult_le_0_compat; assumption).
    assert (H2 : 0 <= k * gamma) by (apply Qmult_le_0_compat; assumption).
    assert (H3 : 0 <= k * gamma * gamma) by (apply Qmult_le_0_compat; assumption).
    lra.
  - ring.
Qed.

Theorem negative_viscosity_refused (mu d : Q) (hMu : mu < 0) (hd : ~ (d == 0)) :
    newtonian_phi mu d < 0.
Proof.
  unfold newtonian_phi.
  assert (Hsq : 0 < d * d).
  { destruct (Qlt_le_dec 0 d).
    - apply Qmult_lt_0_compat; assumption.
    - assert (Hdn : d < 0) by (destruct (Qeq_dec d 0); [contradiction | lra]).
      assert (Hp : 0 < (- d) * (- d)) by (apply Qmult_lt_0_compat; lra).
      assert (Heq : (- d) * (- d) == d * d) by ring. lra. }
  assert (Hp2 : 0 < (- mu) * (d * d)) by (apply Qmult_lt_0_compat; lra).
  assert (Heq2 : (- mu) * (d * d) == - (mu * d * d)) by ring.
  lra.
Qed.
