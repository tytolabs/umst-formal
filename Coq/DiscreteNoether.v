(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ======================================================================== *)
(*  UMSTFormal.DiscreteNoether (FORMAL-DISCRETE-NOETHER-VARIATIONAL)        *)
(*  Discrete variational form of the conserving half: Marsden-West discrete *)
(*  Noether momentum conservation, implicit midpoint exact quadratic        *)
(*  conservation over Q, harmonic oscillator N-step exact conservation, and *)
(*  explicit Euler energy growth (twin of Lean/DiscreteNoether.lean).       *)
(*                                                                          *)
(*  Zero Axiom, Parameter or Admitted.                                      *)
(* ======================================================================== *)

From Stdlib Require Import QArith Lqa.
Open Scope Q_scope.

Definition discrete_momentum (d2L deltaQ : Q) : Q :=
  d2L * deltaQ.

(** Marsden & West (2001) discrete Noether theorem: discrete symmetry
    invariance + discrete Euler-Lagrange implies exact momentum conservation. *)
Theorem discrete_noether_momentum_conserved
    (d2Prev d1Curr d2Curr deltaCurr deltaNext : Q)
    (hSymm : d1Curr * deltaCurr + d2Curr * deltaNext == 0)
    (hDEL : d2Prev + d1Curr == 0) :
    discrete_momentum d2Curr deltaNext == discrete_momentum d2Prev deltaCurr.
Proof.
  unfold discrete_momentum.
  assert (H1 : d1Curr == - d2Prev) by lra.
  rewrite H1 in hSymm.
  lra.
Qed.

(** 2D symmetric quadratic Hamiltonian H(q, p) = (1/2) * (a*q^2 + 2*b*q*p + c*p^2). *)
Definition quad_hamiltonian_2d (a b c q p : Q) : Q :=
  (1 # 2) * (a * q * q + 2 * b * q * p + c * p * p).

(** Implicit midpoint step with canonical antisymmetric Poisson matrix J = [[0, 1], [-1, 0]]
    conserves every 2D symmetric quadratic Hamiltonian exactly over Q. *)
Theorem implicit_midpoint_conserves_quadratic
    (a b c h q0 p0 q1 p1 : Q)
    (hq : q1 - q0 == h * (b * ((q0 + q1) / 2) + c * ((p0 + p1) / 2)))
    (hp : p1 - p0 == - h * (a * ((q0 + q1) / 2) + b * ((p0 + p1) / 2))) :
    quad_hamiltonian_2d a b c q1 p1 == quad_hamiltonian_2d a b c q0 p0.
Proof.
  unfold quad_hamiltonian_2d.
  set (qm := (q0 + q1) / 2).
  set (pm := (p0 + p1) / 2).
  set (gq := a * qm + b * pm).
  set (gp := b * qm + c * pm).
  assert (Hdiff :
    (1 # 2) * (a * q1 * q1 + 2 * b * q1 * p1 + c * p1 * p1) -
    (1 # 2) * (a * q0 * q0 + 2 * b * q0 * p0 + c * p0 * p0) ==
    gq * (q1 - q0) + gp * (p1 - p0)).
  { unfold gq, gp, qm, pm. field. }
  assert (Hstep : gq * (q1 - q0) + gp * (p1 - p0) == 0).
  { rewrite hq, hp. unfold gq, gp, qm, pm. ring. }
  lra.
Qed.

Definition harmonic_energy (q p : Q) : Q :=
  (p * p + q * q) / 2.

Definition harmonic_midpoint_step (h q p : Q) : Q * Q :=
  let d := 4 + h * h in
  (((4 - h * h) * q + 4 * h * p) / d, ((4 - h * h) * p - 4 * h * q) / d).

Fixpoint harmonic_midpoint_iter (h : Q) (n : nat) (qp : Q * Q) : Q * Q :=
  match n with
  | O => qp
  | S k => harmonic_midpoint_iter h k (harmonic_midpoint_step h (fst qp) (snd qp))
  end.

Lemma q_sq_nonneg (x : Q) : 0 <= x * x.
Proof.
  destruct (Qlt_le_dec x 0).
  - assert (H : 0 <= (- x) * (- x)) by (apply Qmult_le_0_compat; lra).
    assert (Heq : (- x) * (- x) == x * x) by ring. lra.
  - apply Qmult_le_0_compat; lra.
Qed.

Lemma harmonic_midpoint_denom_pos (h : Q) : 0 < 4 + h * h.
Proof.
  pose proof (q_sq_nonneg h). lra.
Qed.

Theorem harmonic_midpoint_step_conserves_energy (h q p : Q) :
    let next := harmonic_midpoint_step h q p in
    harmonic_energy (fst next) (snd next) == harmonic_energy q p.
Proof.
  unfold harmonic_midpoint_step, harmonic_energy; simpl.
  assert (Hd : ~ (4 + h * h == 0)) by (pose proof (harmonic_midpoint_denom_pos h); lra).
  field; exact Hd.
Qed.

Theorem harmonic_midpoint_n_steps_conserves_energy (h : Q) (n : nat) (q p : Q) :
    let final := harmonic_midpoint_iter h n (q, p) in
    harmonic_energy (fst final) (snd final) == harmonic_energy q p.
Proof.
  revert q p.
  induction n as [| k IH]; intros q p; simpl.
  - reflexivity.
  - destruct (harmonic_midpoint_step h q p) as [q1 p1] eqn:Hstep.
    rewrite (IH q1 p1).
    pose proof (harmonic_midpoint_step_conserves_energy h q p) as H1.
    rewrite Hstep in H1. exact H1.
Qed.

Definition harmonic_euler_step (h q p : Q) : Q * Q :=
  (q + h * p, p - h * q).

Theorem explicit_euler_grows_harmonic_energy (h q p : Q)
    (hh : ~ (h == 0)) (hPos : 0 < harmonic_energy q p) :
    harmonic_energy q p <
      harmonic_energy (fst (harmonic_euler_step h q p)) (snd (harmonic_euler_step h q p)).
Proof.
  assert (Hident :
    harmonic_energy (fst (harmonic_euler_step h q p)) (snd (harmonic_euler_step h q p)) ==
    (1 + h * h) * harmonic_energy q p).
  { unfold harmonic_euler_step, harmonic_energy; simpl. field. }
  rewrite Hident.
  assert (Hh2 : 0 < h * h).
  { destruct (Qlt_le_dec h 0).
    - assert (H : 0 < (- h) * (- h)) by (apply Qmult_lt_0_compat; lra).
      assert (Heq : (- h) * (- h) == h * h) by ring. lra.
    - assert (Hpos : 0 < h) by lra. apply Qmult_lt_0_compat; exact Hpos. }
  assert (Hdiff : (1 + h * h) * harmonic_energy q p - harmonic_energy q p ==
                  (h * h) * harmonic_energy q p) by ring.
  assert (Hprod : 0 < (h * h) * harmonic_energy q p) by (apply Qmult_lt_0_compat; assumption).
  lra.
Qed.
