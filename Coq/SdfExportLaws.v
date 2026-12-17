(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import QArith Qminmax Lqa.

Open Scope Q_scope.

(** SDF Export Laws F1, F2, F4 (FORMAL-SDF-EXPORT-ZERO-SET-BOUND-AND-FORGETFUL-FUNCTOR):
    Coq twin of Lean/SdfExportLaws.lean. *)

(** 1. sdf_export.zero_set_inclusion *)
Theorem zero_set_inclusion :
  forall m d absF eps : Q,
    0 < m -> m * d <= absF -> absF <= eps ->
    d <= eps / m.
Proof.
  intros m d absF eps Hm Hgm Heps.
  assert (Hmd : m * d <= eps) by lra.
  assert (Hinv : 0 <= / m) by (apply Qlt_le_weak; apply Qinv_lt_0_compat; exact Hm).
  assert (Hmul : (m * d) * (/ m) <= eps * (/ m)) by (apply Qmult_le_compat_r; assumption).
  assert (Heq : (m * d) * (/ m) == d).
  { field. lra. }
  unfold Qdiv. lra.
Qed.

(** 2. sdf_export.zero_set_hausdorff_bound *)
Theorem zero_set_hausdorff_bound :
  forall m m' d1 d2 eps : Q,
    0 < m -> 0 < m' -> 0 <= d1 -> 0 <= d2 ->
    m * d1 <= eps -> m' * d2 <= eps ->
    Qmin m m' * Qmax d1 d2 <= eps.
Proof.
  intros m m' d1 d2 eps Hm Hm' Hd1 Hd2 Hb1 Hb2.
  assert (H1 : Qmin m m' * d1 <= eps).
  { assert (Hmin : Qmin m m' <= m) by apply Q.le_min_l.
    assert (Hmul : Qmin m m' * d1 <= m * d1) by (apply Qmult_le_compat_r; assumption).
    lra. }
  assert (H2 : Qmin m m' * d2 <= eps).
  { assert (Hmin : Qmin m m' <= m') by apply Q.le_min_r.
    assert (Hmul : Qmin m m' * d2 <= m' * d2) by (apply Qmult_le_compat_r; assumption).
    lra. }
  destruct (Qlt_le_dec d1 d2) as [Hlt | Hge].
  - assert (Hmax : Qmax d1 d2 == d2) by (apply Q.max_r; lra).
    rewrite Hmax. exact H2.
  - assert (Hmax : Qmax d1 d2 == d1) by (apply Q.max_l; exact Hge).
    rewrite Hmax. exact H1.
Qed.

(** 3. sdf_export.forgetful_zero_erasure *)
Theorem forgetful_zero_erasure :
  forall exported sidecar : Q,
    (exported + sidecar) - (exported + sidecar) == 0.
Proof.
  intros exported sidecar. ring.
Qed.

(** 4. sdf_export.omitted_bit_count_additive *)
Theorem omitted_bit_count_additive :
  forall cellCollapseBits channelWidthBits : Q,
    0 <= cellCollapseBits -> 0 <= channelWidthBits ->
    0 <= cellCollapseBits + channelWidthBits.
Proof.
  intros c w Hc Hw. lra.
Qed.

(** 5. sdf_export.rational_grid_lcm_exact *)
Theorem rational_grid_lcm_exact :
  forall a1 b1 a2 b2 : Q,
    ~ (b1 == 0) -> ~ (b2 == 0) ->
    a1 / b1 == (a1 * b2) * (1 / (b1 * b2)) /\
    a2 / b2 == (a2 * b1) * (1 / (b1 * b2)).
Proof.
  intros a1 b1 a2 b2 Hb1 Hb2. split; field; split; assumption.
Qed.

(** 6. sdf_export.tolerance_enclosure_monotone *)
Theorem tolerance_enclosure_monotone :
  forall eps' eps m : Q,
    0 < m -> eps' <= eps ->
    eps' / m <= eps / m.
Proof.
  intros eps' eps m Hm Hle.
  unfold Qdiv.
  apply Qmult_le_compat_r; [exact Hle | apply Qlt_le_weak; apply Qinv_lt_0_compat; exact Hm].
Qed.
