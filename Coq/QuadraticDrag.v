(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import QArith Lqa.
Open Scope Q_scope.

Definition drag_power (cD v : Q) : Q := cD * v * v * v.

Theorem quadratic_drag_power_nonneg (cD v : Q) (hC : 0 <= cD) (hv : 0 <= v) :
    0 <= drag_power cD v.
Proof.
  unfold drag_power.
  apply Qmult_le_0_compat; [apply Qmult_le_0_compat; [apply Qmult_le_0_compat; assumption | assumption] | assumption].
Qed.

Theorem flight_energy_nonincreasing (e0 dt cD v : Q)
    (hDt : 0 <= dt) (hC : 0 <= cD) (hv : 0 <= v) :
    e0 - dt * drag_power cD v <= e0.
Proof.
  assert (Hp : 0 <= drag_power cD v) by (apply quadratic_drag_power_nonneg; assumption).
  assert (Hd : 0 <= dt * drag_power cD v) by (apply Qmult_le_0_compat; assumption).
  lra.
Qed.

Theorem negative_drag_refused (cD v : Q) (hC : cD < 0) (hv : 0 < v) :
    drag_power cD v < 0.
Proof.
  unfold drag_power.
  assert (Hv2 : 0 < v * v) by (apply Qmult_lt_0_compat; assumption).
  assert (Hv3 : 0 < v * (v * v)) by (apply Qmult_lt_0_compat; assumption).
  assert (Hpos : 0 < (- cD) * (v * (v * v))) by (apply Qmult_lt_0_compat; lra).
  assert (Heq : (- cD) * (v * (v * v)) == - (cD * v * v * v)) by ring.
  lra.
Qed.
