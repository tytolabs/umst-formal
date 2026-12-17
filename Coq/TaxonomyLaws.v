(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import QArith Lqa.
Open Scope Q_scope.

Definition q_max_tl (a b : Q) : Q := if Qle_bool a b then b else a.

Lemma q_max_tl_l (a b : Q) : a <= q_max_tl a b.
Proof.
  unfold q_max_tl. destruct (Qle_bool a b) eqn:E.
  - apply Qle_bool_iff in E. exact E.
  - lra.
Qed.

Lemma q_max_tl_r (a b : Q) : b <= q_max_tl a b.
Proof.
  unfold q_max_tl. destruct (Qle_bool a b) eqn:E.
  - lra.
  - destruct (Qlt_le_dec b a); [lra | apply Qle_bool_iff in q; rewrite q in E; discriminate].
Qed.

Lemma q_max_tl_lub (a b c : Q) (Ha : a <= c) (Hb : b <= c) : q_max_tl a b <= c.
Proof.
  unfold q_max_tl. destruct (Qle_bool a b); assumption.
Qed.

Theorem galois_diam_ball_iff (d1 d2 h : Q) :
    q_max_tl d1 d2 <= h <-> d1 <= h /\ d2 <= h.
Proof.
  split.
  - intro H. pose proof (q_max_tl_l d1 d2). pose proof (q_max_tl_r d1 d2). split; lra.
  - intros [H1 H2]. apply q_max_tl_lub; assumption.
Qed.

Theorem ultrametric_pointwise_max_triangle (u1xy u1yz u1xz u2xy u2yz u2xz : Q)
    (h1 : u1xz <= q_max_tl u1xy u1yz) (h2 : u2xz <= q_max_tl u2xy u2yz) :
    q_max_tl u1xz u2xz <= q_max_tl (q_max_tl u1xy u2xy) (q_max_tl u1yz u2yz).
Proof.
  apply q_max_tl_lub.
  - assert (Hm : q_max_tl u1xy u1yz <= q_max_tl (q_max_tl u1xy u2xy) (q_max_tl u1yz u2yz)).
    { apply q_max_tl_lub.
      - pose proof (q_max_tl_l u1xy u2xy). pose proof (q_max_tl_l (q_max_tl u1xy u2xy) (q_max_tl u1yz u2yz)). lra.
      - pose proof (q_max_tl_l u1yz u2yz). pose proof (q_max_tl_r (q_max_tl u1xy u2xy) (q_max_tl u1yz u2yz)). lra. }
    lra.
  - assert (Hm : q_max_tl u2xy u2yz <= q_max_tl (q_max_tl u1xy u2xy) (q_max_tl u1yz u2yz)).
    { apply q_max_tl_lub.
      - pose proof (q_max_tl_r u1xy u2xy). pose proof (q_max_tl_l (q_max_tl u1xy u2xy) (q_max_tl u1yz u2yz)). lra.
      - pose proof (q_max_tl_r u1yz u2yz). pose proof (q_max_tl_r (q_max_tl u1xy u2xy) (q_max_tl u1yz u2yz)). lra. }
    lra.
Qed.

Theorem rank_fold_coarsening_monotone (m1 m2 : Q) (h1 : 0 <= m1) (h2 : 0 <= m2) :
    m1 <= m1 + m2 /\ m2 <= m1 + m2 /\ m1 + m2 == m2 + m1.
Proof.
  repeat split; [lra | lra | ring].
Qed.
