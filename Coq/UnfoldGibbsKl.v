(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ======================================================================== *)
(*  UMSTFormal.UnfoldGibbsKl (UNFOLD-GIBBS-KL-IDENTITY)                     *)
(*  Twin of Lean/UnfoldGibbsKl.lean. Zero Axiom, Parameter or Admitted.     *)
(* ======================================================================== *)

From Stdlib Require Import QArith Lqa.
Open Scope Q_scope.

Definition free_energy (kBT u h : Q) : Q :=
  u - kBT * h.

Theorem gibbs_kl_identity (kBT f fEq : Q) (hkBT : 0 < kBT) :
    kBT * ((f - fEq) / kBT) == f - fEq.
Proof.
  field. lra.
Qed.

Theorem gibbs_kl_nonneg_iff (kBT f fEq : Q) (hkBT : 0 < kBT) :
    0 <= (f - fEq) / kBT <-> fEq <= f.
Proof.
  split; intro H.
  - assert (H1 : 0 * kBT <= ((f - fEq) / kBT) * kBT)
      by (apply Qmult_le_compat_r; lra).
    assert (H2 : ((f - fEq) / kBT) * kBT == f - fEq) by (field; lra).
    lra.
  - assert (Hinv : 0 < / kBT) by (apply Qinv_lt_0_compat; exact hkBT).
    assert (H1 : 0 <= (f - fEq) * / kBT) by (apply Qmult_le_0_compat; lra).
    assert (H2 : (f - fEq) / kBT == (f - fEq) * / kBT) by (field; lra).
    lra.
Qed.

Theorem gibbs_channel_free_energy_descent (kBT fEq fBefore fAfter klBefore klAfter : Q)
    (hkBT : 0 < kBT)
    (hBefore : kBT * klBefore == fBefore - fEq)
    (hAfter : kBT * klAfter == fAfter - fEq)
    (hDPI : klAfter <= klBefore) :
    fAfter <= fBefore.
Proof.
  assert (Hmul : klAfter * kBT <= klBefore * kBT)
    by (apply Qmult_le_compat_r; lra).
  assert (Hc1 : kBT * klAfter == klAfter * kBT) by ring.
  assert (Hc2 : kBT * klBefore == klBefore * kBT) by ring.
  lra.
Qed.

Theorem non_gibbs_channel_refused (kBT fEq fBefore fAfter klBefore klAfter : Q)
    (hkBT : 0 < kBT)
    (hBefore : kBT * klBefore == fBefore - fEq)
    (hAfter : kBT * klAfter == fAfter - fEq)
    (hRaise : fBefore < fAfter) :
    ~ (klAfter <= klBefore).
Proof.
  intro hDPI.
  pose proof (gibbs_channel_free_energy_descent kBT fEq fBefore fAfter klBefore klAfter
    hkBT hBefore hAfter hDPI).
  lra.
Qed.

Theorem equilibrium_zero_kl (kBT fEq : Q) (hkBT : ~ (kBT == 0)) :
    (fEq - fEq) / kBT == 0.
Proof.
  field; exact hkBT.
Qed.
