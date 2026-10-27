(* SPDX-FileCopyrightText: 2026 Santhosh Shyamsundar and Santosh Prabhu Shenbagamoorthy *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ===================================================================== *)
(*  UMST-Formal: ConditionalInformation.v                                 *)
(*                                                                        *)
(*  Twin of Lean/ConditionalInformation.lean. The analytic steps are      *)
(*  proved over the reals: the Gibbs term j - r <= j ln(j / r) from       *)
(*  ln x <= x - 1 (gibbs_term), whose sum over a joint with r = p(x)q(y)  *)
(*  is I(X; Y) >= 0, and the entropy term j ln j <= j ln q for            *)
(*  0 <= j <= q (entropy_term_le), whose sum is H(Y) <= H(X, Y), so       *)
(*  I(X; Y) <= H(X). Over the entropies of a history (Y1, Y2): the chain  *)
(*  rule as an identity of entropies (chain_rule), I(X; Y2 | Y1) >= 0     *)
(*  from the data-processing order I(X; Y1) <= I(X; Y1, Y2)               *)
(*  (conditional_nonneg), and zero for a readout of Y1, which carries     *)
(*  that order both ways (readout_conditional_zero). A cyclic turn whose  *)
(*  prediction carries no information admits no work                      *)
(*  (turn_product_cyclic_work_nonpos), the measurement-energy bound of    *)
(*  zero information being zero (zero_info_zero_energy).                  *)
(* ===================================================================== *)

From Stdlib Require Import Reals Lra.
Require Import UMSTFormal.Process.
Require Import UMSTFormal.ClassicalDPI.
Require Import UMSTFormal.PredictionFeedback.

Open Scope R_scope.

(** The Gibbs term: j - r <= j ln(j / r) for j >= 0 and r > 0 (j ln(j / r) is 0 at j = 0). *)
Lemma gibbs_term (j r : R) : 0 <= j -> 0 < r -> j - r <= (if Req_EM_T j 0 then 0 else j * ln (j / r)).
Proof.
  intros hj hr. destruct (Req_EM_T j 0) as [h0 | hne].
  - subst j. lra.
  - assert (hjp : 0 < j) by lra.
    assert (hq : 0 < r / j) by (unfold Rdiv; apply Rmult_lt_0_compat; [lra | apply Rinv_0_lt_compat; lra]).
    pose proof (ln_le_sub_one (r / j) hq) as hl.
    assert (hinv : ln (j / r) = - ln (r / j)).
    { rewrite <- ln_Rinv by exact hq. f_equal. field. split; lra. }
    rewrite hinv.
    assert (hjr : j * (r / j - 1) = r - j) by (field; lra).
    nra.
Qed.

(** The entropy term: j ln j <= j ln q for 0 <= j <= q (each joint mass is at most its column's mass). *)
Lemma entropy_term_le (j q : R) : 0 <= j -> j <= q -> (if Req_EM_T j 0 then 0 else j * ln j) <= (if Req_EM_T j 0 then 0 else j * ln q).
Proof.
  intros hj hq. destruct (Req_EM_T j 0) as [h0 | hne].
  - lra.
  - assert (hjp : 0 < j) by lra.
    apply Rmult_le_compat_l; [lra |].
    destruct (Req_dec j q) as [e | ne].
    + subst q. lra.
    + left. apply ln_increasing; lra.
Qed.

(** I(X; Y) = H(X) + H(Y) - H(X, Y). *)
Definition mutualInformation (hX hY hXY : R) : R := hX + hY - hXY.

(** I(X; Y2 | Y1) = H(X, Y1) + H(Y1, Y2) - H(Y1) - H(X, Y1, Y2). *)
Definition conditionalMutualInformation (hXY1 hY hY1 hXY : R) : R := hXY1 + hY - hY1 - hXY.

(** The chain rule: I(X; Y1, Y2) = I(X; Y1) + I(X; Y2 | Y1). *)
Theorem chain_rule (hX hY1 hXY1 hY hXY : R) :
  mutualInformation hX hY hXY = mutualInformation hX hY1 hXY1 + conditionalMutualInformation hXY1 hY hY1 hXY.
Proof. unfold mutualInformation, conditionalMutualInformation. ring. Qed.

(** I(X; Y2 | Y1) >= 0 from the data-processing order I(X; Y1) <= I(X; Y1, Y2), Y1 a summary of the history. *)
Theorem conditional_nonneg (hX hY1 hXY1 hY hXY : R) :
  mutualInformation hX hY1 hXY1 <= mutualInformation hX hY hXY ->
  0 <= conditionalMutualInformation hXY1 hY hY1 hXY.
Proof. intro h. pose proof (chain_rule hX hY1 hXY1 hY hXY). lra. Qed.

(** A readout of the earlier record: the history is a summary of Y1 too, so the order holds both ways and
    I(X; Y2 | Y1) = 0. *)
Theorem readout_conditional_zero (hX hY1 hXY1 hY hXY : R) :
  mutualInformation hX hY1 hXY1 <= mutualInformation hX hY hXY ->
  mutualInformation hX hY hXY <= mutualInformation hX hY1 hXY1 ->
  conditionalMutualInformation hXY1 hY hY1 hXY = 0.
Proof. intros h1 h2. pose proof (chain_rule hX hY1 hXY1 hY hXY). lra. Qed.

(** The measurement-energy bound I * (k_B T): zero at zero information. *)
Definition measurementEnergyLowerBound (T i : R) : R := i * (kB * T).

Theorem zero_info_zero_energy (T : R) : measurementEnergyLowerBound T 0 = 0.
Proof. unfold measurementEnergyLowerBound. ring. Qed.

(** A cyclic admissible turn whose prediction carries no information extracts at most 0. *)
Theorem turn_product_cyclic_work_nonpos (t : Turn) :
  turnInfo t = 0 -> turnAdmissible t -> turnDeltaF t = 0 -> turnWork t <= 0.
Proof.
  intros hi h hF. pose proof (turn_cyclic_work_le t h hF) as hw.
  rewrite hi in hw. pose proof (zero_info_zero_energy (bathTemp (turnBath t))) as hz.
  unfold measurementEnergyLowerBound in hz. lra.
Qed.
