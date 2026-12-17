(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ======================================================================== *)
(*  UMSTFormal.Fatigue (FORMAL-FATIGUE) — Miner & Paris law as passive      *)
(*  SecondLaw steps. Twin of Lean/Fatigue.lean. Zero Axiom or Admitted.     *)
(* ======================================================================== *)

From Stdlib Require Import QArith Lqa.
Open Scope Q_scope.

Inductive MinerVerdict : Type :=
  | Intact
  | Ruptured.

Definition miner_step (d n nLife : Q) : Q :=
  d + n / nLife.

Definition miner_verdict (d : Q) : MinerVerdict :=
  if Qlt_le_dec d 1 then Intact else Ruptured.

Fixpoint q_pow_fat (x : Q) (m : nat) : Q :=
  match m with
  | O => 1
  | S k => x * q_pow_fat x k
  end.

Definition paris_step (a dN c deltaK : Q) (m : nat) : Q :=
  a + dN * c * q_pow_fat deltaK m.

Lemma q_pow_fat_nonneg (x : Q) (m : nat) (hx : 0 <= x) :
    0 <= q_pow_fat x m.
Proof.
  induction m as [| k IH]; simpl; [lra | apply Qmult_le_0_compat; assumption].
Qed.

Theorem miner_accumulation_monotone (d n nLife : Q)
    (hn : 0 <= n) (hLife : 0 < nLife) :
    d <= miner_step d n nLife /\ 0 <= n / nLife.
Proof.
  assert (Hinv : 0 < / nLife) by (apply Qinv_lt_0_compat; exact hLife).
  assert (Hinc : 0 <= n / nLife).
  { assert (H1 : 0 <= n * / nLife) by (apply Qmult_le_0_compat; lra).
    assert (Heq : n / nLife == n * / nLife) by (field; lra).
    lra. }
  unfold miner_step. split; lra.
Qed.

Theorem miner_rupture_refused (d : Q) (hRup : 1 <= d) :
    miner_verdict d = Ruptured.
Proof.
  unfold miner_verdict.
  destruct (Qlt_le_dec d 1); [lra | reflexivity].
Qed.

Theorem paris_growth_monotone (a dN c deltaK : Q) (m : nat)
    (hdN : 0 <= dN) (hC : 0 <= c) (hK : 0 <= deltaK) :
    a <= paris_step a dN c deltaK m /\ 0 <= dN * c * q_pow_fat deltaK m.
Proof.
  pose proof (q_pow_fat_nonneg deltaK m hK) as Hpow.
  assert (Hinc : 0 <= dN * c * q_pow_fat deltaK m).
  { apply Qmult_le_0_compat; [apply Qmult_le_0_compat; assumption | exact Hpow]. }
  unfold paris_step. split; lra.
Qed.
