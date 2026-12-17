(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ======================================================================== *)
(*  UMSTFormal.BarrierSubcycle (FORMAL-BARRIER-SUBCYCLE)                    *)
(*  Twin of Lean/BarrierSubcycle.lean. Zero Axiom, Parameter or Admitted.   *)
(* ======================================================================== *)

From Stdlib Require Import QArith Lqa Qminmax Lia.
Open Scope Q_scope.

Fixpoint q_pow_bs (x : Q) (n : nat) : Q :=
  match n with
  | O => 1
  | S k => x * q_pow_bs x k
  end.

Definition nat_to_q (n : nat) : Q := inject_Z (Z.of_nat n).

Lemma q_sq_nonneg_bs (x : Q) : 0 <= x * x.
Proof.
  destruct (Qlt_le_dec x 0).
  - assert (H : 0 <= (- x) * (- x)) by (apply Qmult_le_0_compat; lra).
    assert (Heq : (- x) * (- x) == x * x) by ring. lra.
  - apply Qmult_le_0_compat; lra.
Qed.

Lemma nat_to_q_nonneg (n : nat) : 0 <= nat_to_q n.
Proof.
  unfold nat_to_q, Qle; simpl. lia.
Qed.

Lemma nat_to_q_succ (k : nat) : nat_to_q (S k) == nat_to_q k + 1.
Proof.
  unfold nat_to_q.
  replace (Z.of_nat (S k)) with (Z.of_nat k + 1)%Z by lia.
  rewrite inject_Z_plus. reflexivity.
Qed.

Theorem bernoulli_ineq_q (x : Q) (hx : -1 <= x) (n : nat) :
    1 + nat_to_q n * x <= q_pow_bs (1 + x) n.
Proof.
  induction n as [| k IH]; simpl.
  - assert (H0 : 1 + nat_to_q 0 * x == 1) by (unfold nat_to_q; simpl; ring). lra.
  - assert (H1x : 0 <= 1 + x) by lra.
    assert (Hmul : (1 + nat_to_q k * x) * (1 + x) <= q_pow_bs (1 + x) k * (1 + x))
      by (apply Qmult_le_compat_r; assumption).
    assert (Hcomm : (1 + x) * q_pow_bs (1 + x) k == q_pow_bs (1 + x) k * (1 + x)) by ring.
    assert (Hsq : 0 <= nat_to_q k * (x * x))
      by (apply Qmult_le_0_compat; [apply nat_to_q_nonneg | apply q_sq_nonneg_bs]).
    rewrite nat_to_q_succ.
    assert (Hexp : (1 + nat_to_q k * x) * (1 + x) == 1 + (nat_to_q k + 1) * x + nat_to_q k * (x * x)) by ring.
    lra.
Qed.

Theorem bernoulli_subcycle_floor (g : Q) (n : nat) (hn : (0 < n)%nat) (hLe : g <= nat_to_q n) :
    1 - g <= q_pow_bs (1 - g / nat_to_q n) n.
Proof.
  assert (Hnpos : 0 < nat_to_q n).
  { unfold nat_to_q, Qlt; simpl. lia. }
  assert (Hinv : 0 < / nat_to_q n) by (apply Qinv_lt_0_compat; exact Hnpos).
  assert (Hdiv : g / nat_to_q n <= 1).
  { assert (H1 : g * / nat_to_q n <= nat_to_q n * / nat_to_q n)
      by (apply Qmult_le_compat_r; lra).
    assert (Hl : g / nat_to_q n == g * / nat_to_q n) by (field; lra).
    assert (Hr : nat_to_q n * / nat_to_q n == 1) by (field; lra).
    lra. }
  pose proof (bernoulli_ineq_q (- (g / nat_to_q n)) ltac:(lra) n) as HB.
  assert (HL : 1 + nat_to_q n * (- (g / nat_to_q n)) == 1 - g) by (field; lra).
  assert (HR : 1 + - (g / nat_to_q n) == 1 - g / nat_to_q n) by ring.
  assert (Hpow : forall m a b, a == b -> q_pow_bs a m == q_pow_bs b m).
  { induction m as [| m IHm]; intros a b Hab; simpl; [reflexivity | apply Qmult_comp; [exact Hab | apply IHm; exact Hab]]. }
  assert (Hp : q_pow_bs (1 + - (g / nat_to_q n)) n == q_pow_bs (1 - g / nat_to_q n) n)
    by (apply Hpow; exact HR).
  lra.
Qed.

Theorem bernoulli_half_step_refusal (g : Q) :
    ~ ((1 - g / 2) * (1 - g / 2) < 1 - g).
Proof.
  intro Hlt.
  pose proof (q_sq_nonneg_bs (g / 2)) as Hsq.
  assert (Hid : (1 - g / 2) * (1 - g / 2) == 1 - g + (g / 2) * (g / 2)) by field.
  lra.
Qed.

Theorem min_barrier_nonneg_iff (b1 b2 : Q) :
    0 <= Qmin b1 b2 <-> 0 <= b1 /\ 0 <= b2.
Proof.
  split.
  - intro H. split.
    + apply Qle_trans with (Qmin b1 b2); [exact H | apply Q.le_min_l].
    + apply Qle_trans with (Qmin b1 b2); [exact H | apply Q.le_min_r].
  - intros [H1 H2]. apply Q.min_glb; assumption.
Qed.
