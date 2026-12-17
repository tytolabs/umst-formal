(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import QArith Lqa.
Open Scope Q_scope.

Theorem driven_step_admissible (dF wIn kBTI : Q) :
    dF <= wIn + kBTI <-> dF - wIn - kBTI <= 0.
Proof. split; intros H; lra. Qed.

Theorem driven_step_passive_specialization (dF : Q) (H : dF <= 0 + 0) :
    dF <= 0.
Proof. lra. Qed.

Theorem driven_step_violation_refused (dF wIn kBTI : Q) (Hviol : wIn + kBTI < dF) :
    ~ (dF <= wIn + kBTI).
Proof. lra. Qed.
