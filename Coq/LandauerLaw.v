(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)

(* ================================================================== *)
(*  UMST-Formal: LandauerLaw.v                                         *)
(*                                                                     *)
(*  Constructive Coq twin of Lean/LandauerLaw.lean (all 20 items).     *)
(* ================================================================== *)

From Stdlib Require Import Reals Lra RIneq Rpower PeanoNat Lia.

Open Scope R_scope.

Record ProbDist2 := mkProbDist2 {
  pd_p0     : R;
  pd_p1     : R;
  pd_p0_nn  : 0 <= pd_p0;
  pd_p1_nn  : 0 <= pd_p1;
  pd_sumOne : pd_p0 + pd_p1 = 1;
}.

Theorem ext_mass (p q : ProbDist2) (h0 : pd_p0 p = pd_p0 q) (h1 : pd_p1 p = pd_p1 q) :
  pd_p0 p = pd_p0 q /\ pd_p1 p = pd_p1 q.
Proof. split; assumption. Qed.

Lemma two_pos : (0 < 2)%nat.
Proof. lia. Qed.

Definition negMulLog (x : R) : R :=
  match Rle_dec x 0 with
  | left _  => 0
  | right _ => - x * ln x
  end.

Definition shannonEntropy (p : ProbDist2) : R :=
  negMulLog (pd_p0 p) + negMulLog (pd_p1 p).

Definition uniformBinary : ProbDist2 :=
  mkProbDist2 (/ 2) (/ 2) ltac:(lra) ltac:(lra) ltac:(lra).

Definition diracDist0 : ProbDist2 :=
  mkProbDist2 1 0 ltac:(lra) ltac:(lra) ltac:(lra).

Theorem diracEntropy_zero : shannonEntropy diracDist0 = 0.
Proof.
  unfold shannonEntropy, diracDist0, negMulLog. simpl.
  destruct (Rle_dec 1 0); [lra |].
  destruct (Rle_dec 0 0); [| lra].
  rewrite ln_1. ring.
Qed.

Theorem uniformBinaryEntropy : shannonEntropy uniformBinary = ln 2.
Proof.
  unfold shannonEntropy, uniformBinary, negMulLog. simpl.
  destruct (Rle_dec (/ 2) 0); [lra |].
  rewrite ln_Rinv by lra.
  lra.
Qed.

Theorem binaryErasureEntropyDrop :
  shannonEntropy uniformBinary - shannonEntropy diracDist0 = ln 2.
Proof.
  rewrite uniformBinaryEntropy, diracEntropy_zero. lra.
Qed.

Record HeatBath := mkHeatBath {
  bathTemp    : R;
  bathTempPos : 0 < bathTemp;
}.

Record ErasureProcess := mkErasureProcess {
  ep_bath : HeatBath;
  ep_work : R;
}.

(* Predicate 1: eraseSecondLawStep *)
Definition eraseSecondLawStep (proc : ErasureProcess) (prior post : ProbDist2) : Prop :=
  shannonEntropy prior - shannonEntropy post <= ep_work proc / bathTemp (ep_bath proc).

(* Predicate 2: eraseSecondLaw *)
Definition eraseSecondLaw (proc : ErasureProcess) (prior : ProbDist2) : Prop :=
  eraseSecondLawStep proc prior diracDist0.

(* Predicate 3: physicalSecondLawUniformBinary *)
Definition physicalSecondLawUniformBinary (proc : ErasureProcess) : Prop :=
  eraseSecondLaw proc uniformBinary.

Definition landauerTightErasure (T : R) (hT : 0 < T) : ErasureProcess :=
  mkErasureProcess (mkHeatBath T hT) (T * ln 2).

Theorem SecondLaw_landauerTight (T : R) (hT : 0 < T) :
  eraseSecondLaw (landauerTightErasure T hT) uniformBinary.
Proof.
  unfold eraseSecondLaw, eraseSecondLawStep, landauerTightErasure. simpl.
  rewrite binaryErasureEntropyDrop.
  replace (T * ln 2 / T) with (ln 2) by (field; lra).
  lra.
Qed.

Theorem secondLaw_satisfiable : exists proc prior, eraseSecondLaw proc prior.
Proof.
  exists (landauerTightErasure 300 ltac:(lra)), uniformBinary.
  apply SecondLaw_landauerTight.
Qed.

Theorem secondLaw_sequential_compose
    (proc1 proc2 : ErasureProcess) (prior prior' prior'' : ProbDist2)
    (hT : bathTemp (ep_bath proc1) = bathTemp (ep_bath proc2))
    (h1 : eraseSecondLawStep proc1 prior prior')
    (h2 : eraseSecondLawStep proc2 prior' prior'') :
  eraseSecondLawStep (mkErasureProcess (ep_bath proc1) (ep_work proc1 + ep_work proc2)) prior prior''.
Proof.
  unfold eraseSecondLawStep in *. simpl.
  pose proof (bathTempPos (ep_bath proc1)) as Hpos.
  rewrite <- hT in h2.
  replace ((ep_work proc1 + ep_work proc2) / bathTemp (ep_bath proc1))
     with (ep_work proc1 / bathTemp (ep_bath proc1) + ep_work proc2 / bathTemp (ep_bath proc1))
     by (field; lra).
  lra.
Qed.

Theorem secondLaw_sequential_compose_corollary
    (proc1 proc2 : ErasureProcess) (prior : ProbDist2)
    (hT : bathTemp (ep_bath proc1) = bathTemp (ep_bath proc2))
    (hw2 : 0 <= ep_work proc2)
    (h1 : eraseSecondLaw proc1 prior)
    (_h2 : eraseSecondLaw proc2 prior) :
  eraseSecondLaw (mkErasureProcess (ep_bath proc1) (ep_work proc1 + ep_work proc2)) prior.
Proof.
  eapply secondLaw_sequential_compose with (prior' := diracDist0); [exact hT | exact h1 |].
  unfold eraseSecondLawStep.
  pose proof (bathTempPos (ep_bath proc2)) as Hpos2.
  assert (Hdiv : 0 <= ep_work proc2 / bathTemp (ep_bath proc2)).
  { unfold Rdiv. apply Rmult_le_pos; [exact hw2 | left; apply Rinv_0_lt_compat; exact Hpos2]. }
  lra.
Qed.

Theorem physicalSecondLaw_landauerTight (T : R) (hT : 0 < T) :
  physicalSecondLawUniformBinary (landauerTightErasure T hT).
Proof. exact (SecondLaw_landauerTight T hT). Qed.

Theorem SecondLaw_unitBathOneWork :
  physicalSecondLawUniformBinary (mkErasureProcess (mkHeatBath 1 ltac:(lra)) 1).
Proof.
  unfold physicalSecondLawUniformBinary, eraseSecondLaw, eraseSecondLawStep. simpl.
  rewrite binaryErasureEntropyDrop.
  replace (1 / 1) with 1 by lra.
  pose proof (exp_ineq1_le (ln 2)) as Hexp.
  rewrite exp_ln in Hexp by lra.
  lra.
Qed.

Lemma log_two_pos : 0 < ln 2.
Proof. rewrite <- ln_1. apply ln_increasing; lra. Qed.

Theorem landauerBound (proc : ErasureProcess)
    (hSL : physicalSecondLawUniformBinary proc) :
  ep_work proc >= bathTemp (ep_bath proc) * ln 2.
Proof.
  unfold physicalSecondLawUniformBinary, eraseSecondLaw, eraseSecondLawStep in hSL.
  rewrite binaryErasureEntropyDrop in hSL.
  pose proof (bathTempPos (ep_bath proc)) as Hpos.
  apply Rmult_le_compat_l with (r := bathTemp (ep_bath proc)) in hSL; [| lra].
  replace (bathTemp (ep_bath proc) * (ep_work proc / bathTemp (ep_bath proc)))
     with (ep_work proc) in hSL by (field; lra).
  lra.
Qed.

Theorem landauerBound_pos (proc : ErasureProcess)
    (hSL : physicalSecondLawUniformBinary proc) :
  0 < ep_work proc.
Proof.
  pose proof (landauerBound proc hSL).
  pose proof (bathTempPos (ep_bath proc)).
  pose proof log_two_pos.
  nra.
Qed.

Theorem landauerBound_300K (proc : ErasureProcess)
    (htemp : bathTemp (ep_bath proc) = 300)
    (hSL : physicalSecondLawUniformBinary proc) :
  ep_work proc >= 300 * ln 2.
Proof.
  pose proof (landauerBound proc hSL) as Hb.
  rewrite htemp in Hb. exact Hb.
Qed.

Definition kB : R := 1380649 / 10 ^ 29.

Lemma kB_pos : 0 < kB.
Proof. unfold kB. lra. Qed.

Definition landauerEnergyAt (T : R) : R := kB * T * ln 2.

Theorem landauerEnergy_300K_pos : 0 < landauerEnergyAt 300.
Proof.
  unfold landauerEnergyAt.
  pose proof kB_pos. pose proof log_two_pos. nra.
Qed.
