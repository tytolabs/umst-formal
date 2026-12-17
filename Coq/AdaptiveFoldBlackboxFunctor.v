(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import QArith Lqa.
Open Scope Q_scope.

Definition blackbox_power (g x : Q) : Q := g * x * x.

Lemma q_sq_nonneg_bb (x : Q) : 0 <= x * x.
Proof.
  destruct (Qlt_le_dec x 0).
  - assert (H : 0 <= (- x) * (- x)) by (apply Qmult_le_0_compat; lra).
    assert (Heq : (- x) * (- x) == x * x) by ring. lra.
  - apply Qmult_le_0_compat; assumption.
Qed.

Theorem blackbox_preserves_passivity (g x : Q) (hg : 0 <= g) :
    0 <= blackbox_power g x.
Proof.
  unfold blackbox_power.
  assert (Hsq : 0 <= x * x) by apply q_sq_nonneg_bb.
  assert (Hmul : 0 <= g * (x * x)) by (apply Qmult_le_0_compat; assumption).
  assert (Heq : g * x * x == g * (x * x)) by ring. lra.
Qed.

Theorem blackbox_parallel_functor_law (g1 g2 x : Q) (h1 : 0 <= g1) (h2 : 0 <= g2) :
    blackbox_power (g1 + g2) x == blackbox_power g1 x + blackbox_power g2 x /\
    0 <= blackbox_power (g1 + g2) x.
Proof.
  split.
  - unfold blackbox_power. ring.
  - apply blackbox_preserves_passivity. lra.
Qed.

Theorem blackbox_series_functor_law (r1 r2 j g x : Q) (hg : g < 0) (hx : ~ (x == 0)) :
    blackbox_power (r1 + r2) j == blackbox_power r1 j + blackbox_power r2 j /\
    blackbox_power g x < 0.
Proof.
  split.
  - unfold blackbox_power. ring.
  - unfold blackbox_power.
    assert (Hsq : 0 < x * x).
    { destruct (Qlt_le_dec 0 x).
      - apply Qmult_lt_0_compat; assumption.
      - assert (Hxn : x < 0) by (destruct (Qeq_dec x 0); [contradiction | lra]).
        assert (Hp : 0 < (- x) * (- x)) by (apply Qmult_lt_0_compat; lra).
        assert (Heq : (- x) * (- x) == x * x) by ring. lra. }
    assert (Hpos : 0 < (- g) * (x * x)) by (apply Qmult_lt_0_compat; lra).
    assert (Heq2 : (- g) * (x * x) == - (g * x * x)) by ring. lra.
Qed.
