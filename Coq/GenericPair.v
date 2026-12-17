(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import QArith Lqa.

Open Scope Q_scope.

(** GENERIC Pair (FORMAL-GENERIC-PAIR-CONSERVING-HALF):
    Coq twin of Lean/GenericPair.lean. *)

Lemma sq_nonneg_gp : forall u : Q, 0 <= u * u.
Proof.
  intro u.
  destruct (Qlt_le_dec u 0) as [Hneg | Hpos].
  - assert (H : (- u) * (- u) == u * u) by ring.
    rewrite <- H. apply Qmult_le_0_compat; lra.
  - apply Qmult_le_0_compat; lra.
Qed.

(** 1. generic_pair.poisson_conserves_energy *)
Theorem poisson_conserves_energy :
  forall l e1 e2 : Q,
    e1 * (l * e2) + e2 * (- l * e1) == 0.
Proof.
  intros l e1 e2. ring.
Qed.

(** 2. generic_pair.friction_entropy_nondecreasing *)
Theorem friction_entropy_nondecreasing :
  forall m1 m2 s1 s2 : Q,
    0 <= m1 -> 0 <= m2 ->
    0 <= m1 * (s1 * s1) + m2 * (s2 * s2).
Proof.
  intros m1 m2 s1 s2 Hm1 Hm2.
  assert (H1 : 0 <= m1 * (s1 * s1)) by (apply Qmult_le_0_compat; [exact Hm1 | apply sq_nonneg_gp]).
  assert (H2 : 0 <= m2 * (s2 * s2)) by (apply Qmult_le_0_compat; [exact Hm2 | apply sq_nonneg_gp]).
  lra.
Qed.

(** 3. generic_pair.degeneracy_energy_conserved *)
Theorem degeneracy_energy_conserved :
  forall eDotL eDotM : Q,
    eDotL == 0 -> eDotM == 0 -> eDotL + eDotM == 0.
Proof.
  intros eDotL eDotM HL HM. lra.
Qed.

(** 4. generic_pair.degeneracy_entropy_monotone *)
Theorem degeneracy_entropy_monotone :
  forall sDotL sDotM : Q,
    sDotL == 0 -> 0 <= sDotM -> 0 <= sDotL + sDotM.
Proof.
  intros sDotL sDotM HL HM. lra.
Qed.

(** 5. generic_pair.free_energy_lyapunov *)
Theorem free_energy_lyapunov :
  forall eDot temp sDot : Q,
    eDot == 0 -> 0 <= temp -> 0 <= sDot ->
    eDot - temp * sDot <= 0.
Proof.
  intros eDot temp sDot HE HT HS.
  assert (HTS : 0 <= temp * sDot) by (apply Qmult_le_0_compat; assumption).
  lra.
Qed.
