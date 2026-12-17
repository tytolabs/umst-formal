(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import QArith Lqa.
Open Scope Q_scope.

Theorem heal_preserves_admitted_history (admitted healed : Q) (hHeal : 0 <= healed) :
    admitted <= admitted + healed.
Proof. lra. Qed.

Theorem heal_compose_monotone (admitted h1 h2 : Q) (hh1 : 0 <= h1) (hh2 : 0 <= h2) :
    admitted <= admitted + h1 /\ admitted + h1 <= admitted + h1 + h2.
Proof. split; lra. Qed.

Theorem heal_loss_refused (before after : Q) (hLoss : after < before) :
    ~ (before <= after).
Proof. lra. Qed.
