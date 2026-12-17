(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import QArith Lqa.
Open Scope Q_scope.

Theorem dec_dd_zero_triangle (x0 x1 x2 : Q) :
    (x1 - x0) + (x2 - x1) - (x2 - x0) == 0.
Proof. ring. Qed.

Theorem dec_adjoint_identity (x0 x1 x2 j01 j12 j02 : Q) :
    (x1 - x0) * j01 + (x2 - x1) * j12 + (x2 - x0) * j02 ==
    x0 * (- j01 - j02) + x1 * (j01 - j12) + x2 * (j12 + j02).
Proof. ring. Qed.

Theorem dec_closed_conservation (j01 j12 j02 : Q) :
    (- j01 - j02) + (j01 - j12) + (j12 + j02) == 0.
Proof. ring. Qed.
