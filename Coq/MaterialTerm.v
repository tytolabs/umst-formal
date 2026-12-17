(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import QArith Lqa.

Open Scope Q_scope.

(** Material Term Admissibility by Structural Induction
    (FORMAL-MATERIAL-TERM-ADMISSIBLE-BY-INDUCTION):
    Coq twin of Lean/MaterialTerm.lean. *)

(** 1. material_term.phase_admissible *)
Theorem phase_admissible :
  forall d : Q, 0 <= d -> 0 <= d.
Proof.
  intros d Hd. exact Hd.
Qed.

(** 2. material_term.mix_admissible *)
Theorem mix_admissible :
  forall w1 w2 d1 d2 : Q,
    0 <= w1 -> 0 <= w2 -> 0 <= d1 -> 0 <= d2 ->
    0 <= w1 * d1 + w2 * d2.
Proof.
  intros w1 w2 d1 d2 Hw1 Hw2 Hd1 Hd2.
  assert (H1 : 0 <= w1 * d1) by (apply Qmult_le_0_compat; assumption).
  assert (H2 : 0 <= w2 * d2) by (apply Qmult_le_0_compat; assumption).
  lra.
Qed.

(** 3. material_term.process_admissible *)
Theorem process_admissible :
  forall workFloor d : Q,
    0 <= workFloor -> workFloor <= d -> 0 <= d.
Proof.
  intros workFloor d Hf Hm. lra.
Qed.

(** 4. material_term.couple_admissible *)
Theorem couple_admissible :
  forall d1 d2 seamD : Q,
    0 <= d1 -> 0 <= d2 -> 0 <= seamD ->
    0 <= d1 + d2 + seamD.
Proof.
  intros d1 d2 seamD H1 H2 Hs. lra.
Qed.

(** 5. material_term.open_admissible *)
Theorem open_admissible :
  forall dInt wIn massFlux : Q,
    0 <= dInt -> 0 <= wIn + massFlux ->
    0 <= dInt + (wIn + massFlux).
Proof.
  intros dInt wIn massFlux Hd Hb. lra.
Qed.

(** 6. material_term.absent_admissible *)
Theorem absent_admissible : 0 <= 0.
Proof.
  lra.
Qed.
