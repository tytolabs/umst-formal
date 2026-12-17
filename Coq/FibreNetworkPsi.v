(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ======================================================================== *)
(*  UMSTFormal.FibreNetworkPsi (FORMAL-FIBRE-NETWORK-PSI-CONVEX)            *)
(*  van Wyk (1946) compression free energy convexity & typed domain         *)
(*  refusal. Twin of Lean/FibreNetworkPsi.lean. Zero Axiom or Admitted.     *)
(* ======================================================================== *)

From Stdlib Require Import QArith Lqa.
Open Scope Q_scope.

Inductive FibreEval : Type :=
  | Evaluated : Q -> FibreEval
  | Refused  : FibreEval.

Definition van_wyk_psi (c nu0 nu : Q) : Q :=
  c * (nu - nu0) * (nu - nu0) * (nu - nu0).

Definition van_wyk_dpsi (c nu0 nu : Q) : Q :=
  3 * c * (nu - nu0) * (nu - nu0).

Definition eval_van_wyk (c nu0 nu : Q) : FibreEval :=
  if Qlt_le_dec nu nu0 then Refused
  else if Qlt_le_dec c 0 then Refused
  else Evaluated (van_wyk_psi c nu0 nu).

Lemma q_sq_nonneg_fn (x : Q) : 0 <= x * x.
Proof.
  destruct (Qlt_le_dec x 0).
  - assert (H : 0 <= (- x) * (- x)) by (apply Qmult_le_0_compat; lra).
    assert (Heq : (- x) * (- x) == x * x) by ring. lra.
  - apply Qmult_le_0_compat; lra.
Qed.

Theorem van_wyk_psi_nonneg (c nu0 nu : Q) (hC : 0 <= c) (hDom : nu0 <= nu) :
    0 <= van_wyk_psi c nu0 nu.
Proof.
  unfold van_wyk_psi.
  apply Qmult_le_0_compat; [| lra].
  apply Qmult_le_0_compat; [| lra].
  apply Qmult_le_0_compat; lra.
Qed.

Theorem van_wyk_psi_convex (c nu0 nu1 nu2 : Q)
    (hC : 0 <= c) (h1 : nu0 <= nu1) (h2 : nu0 <= nu2) :
    van_wyk_psi c nu0 nu1 + van_wyk_dpsi c nu0 nu1 * (nu2 - nu1) <= van_wyk_psi c nu0 nu2.
Proof.
  unfold van_wyk_psi, van_wyk_dpsi.
  assert (Hgap :
    c * (nu2 - nu0) * (nu2 - nu0) * (nu2 - nu0) -
    (c * (nu1 - nu0) * (nu1 - nu0) * (nu1 - nu0) + 3 * c * (nu1 - nu0) * (nu1 - nu0) * (nu2 - nu1)) ==
    c * ((nu2 - nu1) * (nu2 - nu1)) * ((nu2 - nu0) + 2 * (nu1 - nu0))) by ring.
  assert (Hnn : 0 <= c * ((nu2 - nu1) * (nu2 - nu1)) * ((nu2 - nu0) + 2 * (nu1 - nu0))).
  { apply Qmult_le_0_compat; [| lra].
    apply Qmult_le_0_compat; [exact hC | apply q_sq_nonneg_fn]. }
  lra.
Qed.

Theorem van_wyk_outside_domain_refused (c nu0 nu : Q) (hOut : nu < nu0) :
    eval_van_wyk c nu0 nu = Refused.
Proof.
  unfold eval_van_wyk.
  destruct (Qlt_le_dec nu nu0); [reflexivity | lra].
Qed.
