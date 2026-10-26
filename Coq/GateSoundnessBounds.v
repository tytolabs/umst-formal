(* SPDX-FileCopyrightText: 2026 Santhosh Shyamsundar and Santosh Prabhu Shenbagamoorthy *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ===================================================================== *)
(*  UMST-Formal: GateSoundnessBounds.v                                    *)
(*                                                                        *)
(*  Twin of Lean/UMST/GateSoundnessBounds.lean: the three bounds the      *)
(*  gate-soundness monitor of umst-adk reads. (1) Every recurrence rate   *)
(*  at or above the upper enclosure u of 1 - alpha^(1/n) is rejected at  *)
(*  level alpha: (1 - u)^n <= alpha and u <= p <= 1 give                 *)
(*  (1 - p)^n <= alpha. (2) Two independent labels false with            *)
(*  probabilities at most f1 and f2 are both false with probability at   *)
(*  most f1 f2. (3) Ville's inequality over a finite horizon for the     *)
(*  monitor's supermartingale (factor g1 at a recurrence of probability  *)
(*  p, g0 otherwise, p g1 + (1 - p) g0 <= 1): c * cross <= m, and at     *)
(*  m = 1, c alpha = 1 the crossing probability is at most alpha; the    *)
(*  likelihood-ratio factors averaging to one at the tolerance eps with  *)
(*  g0 <= g1 satisfy the hypothesis at every p <= eps.                   *)
(* ===================================================================== *)

From Stdlib Require Import Reals Lra Psatz.
Open Scope R_scope.

(** Law 1: every recurrence rate at or above the upper enclosure is rejected at level alpha. *)
Theorem zero_recurrence_bound (n : nat) (alpha u p : R) :
  u <= p -> p <= 1 -> (1 - u) ^ n <= alpha -> (1 - p) ^ n <= alpha.
Proof.
  intros hup hp hu.
  apply Rle_trans with ((1 - u) ^ n); [| exact hu].
  apply pow_incr. lra.
Qed.

(** Law 2: two independent labels false with probabilities at most f1 and f2 are both false with probability at most
    f1 f2. *)
Theorem concordance_bound (a b f1 f2 j : R) :
  0 <= a -> a <= f1 -> 0 <= b -> b <= f2 -> j = a * b -> j <= f1 * f2.
Proof.
  intros ha haf hb hbf hj. rewrite hj.
  apply Rmult_le_compat; assumption.
Qed.

(** The probability that the e-process started at m reaches c within T closes. *)
Fixpoint cross (c p g0 g1 : R) (T : nat) (m : R) : R :=
  match T with
  | O => if Rle_dec c m then 1 else 0
  | S T' => if Rle_dec c m then 1
            else p * cross c p g0 g1 T' (m * g1) + (1 - p) * cross c p g0 g1 T' (m * g0)
  end.

(** Law 3: Ville's inequality over a finite horizon for the monitor's supermartingale. *)
Theorem ville_finite_horizon (c p g0 g1 : R) :
  0 <= p -> p <= 1 -> 0 <= g0 -> 0 <= g1 -> p * g1 + (1 - p) * g0 <= 1 ->
  forall (T : nat) (m : R), 0 <= m -> c * cross c p g0 g1 T m <= m.
Proof.
  intros hp0 hp1 hg0 hg1 hs T.
  induction T as [| T IH]; intros m hm; simpl.
  - destruct (Rle_dec c m); lra.
  - destruct (Rle_dec c m) as [h | h]; [lra |].
    pose proof (IH (m * g1) (Rmult_le_pos _ _ hm hg1)) as h1.
    pose proof (IH (m * g0) (Rmult_le_pos _ _ hm hg0)) as h0.
    replace (c * (p * cross c p g0 g1 T (m * g1) + (1 - p) * cross c p g0 g1 T (m * g0)))
      with (p * (c * cross c p g0 g1 T (m * g1)) + (1 - p) * (c * cross c p g0 g1 T (m * g0))) by ring.
    apply Rle_trans with (p * (m * g1) + (1 - p) * (m * g0)).
    + apply Rplus_le_compat; apply Rmult_le_compat_l; lra.
    + replace (p * (m * g1) + (1 - p) * (m * g0)) with (m * (p * g1 + (1 - p) * g0)) by ring.
      apply Rle_trans with (m * 1); [apply Rmult_le_compat_l; lra | lra].
Qed.

(** Law 3 at the monitor's level: started at 1, the e-process reaches 1/alpha within any horizon with probability at
    most alpha. *)
Theorem ville_level (alpha c p g0 g1 : R) (T : nat) :
  0 <= alpha -> c * alpha = 1 -> 0 <= p -> p <= 1 -> 0 <= g0 -> 0 <= g1 -> p * g1 + (1 - p) * g0 <= 1 ->
  cross c p g0 g1 T 1 <= alpha.
Proof.
  intros ha hc hp0 hp1 hg0 hg1 hs.
  pose proof (ville_finite_horizon c p g0 g1 hp0 hp1 hg0 hg1 hs T 1 ltac:(lra)) as h.
  replace (cross c p g0 g1 T 1) with (alpha * (c * cross c p g0 g1 T 1)).
  - apply Rle_trans with (alpha * 1); [apply Rmult_le_compat_l; lra | lra].
  - replace (alpha * (c * cross c p g0 g1 T 1)) with ((c * alpha) * cross c p g0 g1 T 1) by ring.
    rewrite hc. ring.
Qed.

(** Law 3, its hypothesis at the monitor's factors: factors averaging to one at the tolerance eps, with g0 <= g1, give a
    supermartingale at every recurrence probability p <= eps. *)
Theorem likelihood_ratio_supermartingale (eps p g0 g1 : R) :
  p <= eps -> g0 <= g1 -> eps * g1 + (1 - eps) * g0 = 1 -> p * g1 + (1 - p) * g0 <= 1.
Proof.
  intros hpe hg havg.
  pose proof (Rmult_le_pos (eps - p) (g1 - g0) ltac:(lra) ltac:(lra)) as hprod.
  nra.
Qed.
