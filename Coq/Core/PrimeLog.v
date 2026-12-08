(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ===================================================================== *)
(*  UMST-Formal: Core/PrimeLog.v                                          *)
(*                                                                        *)
(*  Twin of Lean/Core/PrimeLog.lean: prime-exponent canonical valuation,  *)
(*  logarithm of a prime-power product as an exact integer combination,   *)
(*  per-prime enclosure width = sum |e_p| (hi_p - lo_p), decision sound.  *)
(*  Zero unproved obligations.                                            *)
(* ===================================================================== *)

From Stdlib Require Import Reals QArith Qreals ZArith List Lra Lia.
Import ListNotations.

Open Scope R_scope.

(** Canonical prime-exponent invariance across unreduced integer encodings (a, b) and (c, d)
    with a * d = c * b for any additive p-adic valuation v (v (x * y) = v x + v y). *)
Theorem prime_exponent_canonical (v : nat -> Z) (a b c d : nat) :
  (forall x y, v (x * y)%nat = (v x + v y)%Z) ->
  (a * d = c * b)%nat ->
  (v a - v b = v c - v d)%Z.
Proof.
  intros hmul heq.
  assert (h1 : v (a * d)%nat = v (c * b)%nat) by (rewrite heq; reflexivity).
  rewrite hmul, hmul in h1.
  lia.
Qed.

(** Product of positive reals raised to integer powers (represented via Rpower/ln). *)
Fixpoint logLinearSum (ts : list (R * R)) : R :=
  match ts with
  | [] => 0
  | (e, lp) :: rest => e * lp + logLinearSum rest
  end.

Fixpoint prodExp (ts : list (R * R)) : R :=
  match ts with
  | [] => 1
  | (e, lp) :: rest => exp (e * lp) * prodExp rest
  end.

Theorem log_rat_eq_sum (ts : list (R * R)) :
  ln (prodExp ts) = logLinearSum ts.
Proof.
  induction ts as [| [e lp] rest ih].
  - simpl. exact ln_1.
  - simpl.
    assert (hp : 0 < prodExp rest).
    { clear ih. induction rest as [| [e' lp'] rs ihr].
      - simpl. lra.
      - simpl. apply Rmult_lt_0_compat; [apply exp_pos | exact ihr]. }
    rewrite ln_mult; [| apply exp_pos | exact hp].
    rewrite ln_exp, ih. reflexivity.
Qed.

Record EnclosedTerm := mkEnclosedTerm {
  et_exp : R;
  et_lo  : R;
  et_hi  : R
}.

Definition signedLo (t : EnclosedTerm) : R :=
  if Rle_dec 0 (et_exp t) then et_exp t * et_lo t else et_exp t * et_hi t.

Definition signedHi (t : EnclosedTerm) : R :=
  if Rle_dec 0 (et_exp t) then et_exp t * et_hi t else et_exp t * et_lo t.

Theorem log_rat_enclosure_term (t : EnclosedTerm) (x : R) :
  et_lo t <= x -> x <= et_hi t ->
  signedHi t - signedLo t = Rabs (et_exp t) * (et_hi t - et_lo t) /\
  signedLo t <= et_exp t * x /\
  et_exp t * x <= signedHi t.
Proof.
  intros hlo hhi.
  unfold signedLo, signedHi.
  destruct (Rle_dec 0 (et_exp t)) as [he | he].
  - rewrite Rabs_pos_eq by exact he.
    split; [ring |].
    split; [apply Rmult_le_compat_l; lra | apply Rmult_le_compat_l; lra].
  - assert (hneg : et_exp t < 0) by lra.
    rewrite Rabs_left by exact hneg.
    split; [ring |].
    split; nra.
Qed.

Theorem decision_sound (lo hi val rhs lhs : R) :
  lo <= val -> val <= hi ->
  (hi <= rhs -> val <= rhs) /\
  (lhs <= lo -> lhs <= val) /\
  (hi < rhs -> val < rhs) /\
  (lhs < lo -> lhs < val).
Proof.
  intros hlo hhi. repeat split; intro h; lra.
Qed.
