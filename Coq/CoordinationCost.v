(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)

(* ===================================================================== *)
(*  UMST-Formal: CoordinationCost.v                                       *)
(*                                                                        *)
(*  Constructive Coq twin of Lean/CoordinationCost.lean (all 39 theorems).*)
(* ===================================================================== *)

From Stdlib Require Import Reals Lra List.
Import ListNotations.

Open Scope R_scope.

Definition kBoltzmannSI : R := 1380649 / 10 ^ 29.
Definition kB : R := kBoltzmannSI.
Definition speedOfLightSI : R := 299792458.

Lemma kBoltzmannSI_pos : 0 < kBoltzmannSI.
Proof. unfold kBoltzmannSI. lra. Qed.

Lemma log_two_pos : 0 < ln 2.
Proof. rewrite <- ln_1. apply ln_increasing; lra. Qed.

Lemma speedOfLightSI_pos : 0 < speedOfLightSI.
Proof. unfold speedOfLightSI. lra. Qed.

Definition landauerBitEnergy (T : R) : R := kBoltzmannSI * T * ln 2.
Definition landauerEnergyAt (T : R) : R := kB * T * ln 2.
Definition massEquivalent (T : R) : R := landauerBitEnergy T / (speedOfLightSI ^ 2).

Definition listSum (l : list R) : R := fold_right Rplus 0 l.

Record JointDist := mkJointDist {
  jd_hX    : R;
  jd_hY    : R;
  jd_hXY   : R;
}.

Definition productJoint (hX hY : R) : JointDist := mkJointDist hX hY (hX + hY).
Definition mutualInformation (J : JointDist) : R := jd_hX J + jd_hY J - jd_hXY J.
Definition mutualInformationBits (J : JointDist) : R := mutualInformation J / ln 2.
Definition measurementEnergyLowerBound (T : R) (J : JointDist) : R := kB * T * mutualInformation J.

Definition coordinationSavingJoules (miBits T : R) : R := landauerBitEnergy T * miBits.
Definition landauerCostJoules (bits T : R) : R := coordinationSavingJoules bits T.
Definition coordinationMassEquivalentKg (miBits T : R) : R := massEquivalent T * miBits.
Definition multiInformationNats (marginals : list R) (joint : R) : R := listSum marginals - joint.
Definition multiInformationBits (marginals : list R) (joint : R) : R :=
  multiInformationNats marginals joint / ln 2.
Definition coordinationSavingGlobalJoules (multiInfoBits T : R) : R :=
  coordinationSavingJoules multiInfoBits T.
Definition globalCoordinationSavingJoules (multiInfoBits T : R) : R :=
  coordinationSavingGlobalJoules multiInfoBits T.
Definition independentMinusJointDelta (independentBits jointBits T : R) : R :=
  coordinationSavingJoules independentBits T - coordinationSavingJoules jointBits T.

Record CoordinationReport := mkCoordinationReport {
  cr_mutualInfoBits   : R;
  cr_temperatureKelvin : R;
  cr_savingJoules     : R;
  cr_massEquivalentKg : R;
}.

Definition mkReport (miBits T : R) : CoordinationReport :=
  mkCoordinationReport miBits T (coordinationSavingJoules miBits T) (coordinationMassEquivalentKg miBits T).

Definition mkGlobalReport (multiInfoBits T : R) : CoordinationReport :=
  mkReport multiInfoBits T.

Record PhysicalMiChannel := mkPhysicalMiChannel {
  pmc_joint : JointDist;
}.

Definition physicalMiBits (ch : PhysicalMiChannel) : R :=
  mutualInformationBits (pmc_joint ch).

Record PhysicalMultiInfoChannel := mkPhysicalMultiInfoChannel {
  pmic_marginals : list R;
  pmic_joint     : R;
}.

Definition physicalMultiInfoBits (ch : PhysicalMultiInfoChannel) : R :=
  multiInformationBits (pmic_marginals ch) (pmic_joint ch).

Definition physicalMultiInfoChannel_pair (J : JointDist) : PhysicalMultiInfoChannel :=
  mkPhysicalMultiInfoChannel [jd_hX J; jd_hY J] (jd_hXY J).

(* ---- All 39 Theorems ---- *)

Theorem landauerBitEnergy_eq_landauerEnergyAt (T : R) :
  landauerBitEnergy T = landauerEnergyAt T.
Proof. reflexivity. Qed.

Theorem coordinationSaving_eq_landauerCost (miBits T : R) :
  coordinationSavingJoules miBits T = landauerCostJoules miBits T.
Proof. reflexivity. Qed.

Theorem coordinationSaving_eq_landauerEnergyAt (miBits T : R) :
  coordinationSavingJoules miBits T = miBits * landauerEnergyAt T.
Proof. unfold coordinationSavingJoules, landauerBitEnergy, landauerEnergyAt, kB. ring. Qed.

Theorem coordinationSaving_zero (T : R) :
  coordinationSavingJoules 0 T = 0.
Proof. unfold coordinationSavingJoules. ring. Qed.

Theorem coordinationSaving_linear (a miBits T : R) :
  coordinationSavingJoules (a * miBits) T = a * coordinationSavingJoules miBits T.
Proof. unfold coordinationSavingJoules. ring. Qed.

Theorem coordinationSaving_additive (mi1 mi2 T : R) :
  coordinationSavingJoules (mi1 + mi2) T =
    coordinationSavingJoules mi1 T + coordinationSavingJoules mi2 T.
Proof. unfold coordinationSavingJoules. ring. Qed.

Theorem coordinationSaving_one_bit (T : R) :
  coordinationSavingJoules 1 T = landauerBitEnergy T.
Proof. unfold coordinationSavingJoules. ring. Qed.

Theorem coordinationSaving_temp_scaling (miBits a T : R) (_ha : 0 < a) :
  coordinationSavingJoules miBits (a * T) = a * coordinationSavingJoules miBits T.
Proof. unfold coordinationSavingJoules, landauerBitEnergy. ring. Qed.

Theorem coordinationMassEquivalent_eq_div (miBits T : R) :
  coordinationMassEquivalentKg miBits T =
    coordinationSavingJoules miBits T / (speedOfLightSI ^ 2).
Proof. unfold coordinationMassEquivalentKg, massEquivalent, coordinationSavingJoules. lra. Qed.

Theorem coordinationMassEquivalent_temp_scaling (miBits a T : R) (ha : 0 < a) :
  coordinationMassEquivalentKg miBits (a * T) =
    a * coordinationMassEquivalentKg miBits T.
Proof.
  rewrite !coordinationMassEquivalent_eq_div.
  rewrite (coordinationSaving_temp_scaling miBits a T ha).
  lra.
Qed.

Theorem multiInformationNats_eq_sum_sub (marginals joint : R) :
  multiInformationNats [marginals] joint = marginals - joint.
Proof. unfold multiInformationNats, listSum. simpl. ring. Qed.

Theorem multiInformationNats_pair (hX hY joint : R) :
  multiInformationNats [hX; hY] joint = hX + hY - joint.
Proof. unfold multiInformationNats, listSum. simpl. ring. Qed.

Theorem multiInformationBits_pair (hX hY joint : R) :
  multiInformationBits [hX; hY] joint = (hX + hY - joint) / ln 2.
Proof. unfold multiInformationBits. rewrite multiInformationNats_pair. reflexivity. Qed.

Theorem multiInformationNats_zero (marginals : list R) (joint : R)
    (h : listSum marginals = joint) :
  multiInformationNats marginals joint = 0.
Proof. unfold multiInformationNats. lra. Qed.

Theorem multiInformationBits_zero (marginals : list R) (joint : R)
    (h : listSum marginals = joint) :
  multiInformationBits marginals joint = 0.
Proof. unfold multiInformationBits. rewrite (multiInformationNats_zero _ _ h). lra. Qed.

Theorem multiInformationNats_nonneg (marginals : list R) (joint : R)
    (h : joint <= listSum marginals) :
  0 <= multiInformationNats marginals joint.
Proof. unfold multiInformationNats. lra. Qed.

Theorem multiInformationBits_nonneg (marginals : list R) (joint : R)
    (h : joint <= listSum marginals) :
  0 <= multiInformationBits marginals joint.
Proof.
  unfold multiInformationBits.
  pose proof log_two_pos as Hln.
  pose proof (multiInformationNats_nonneg marginals joint h) as Hnn.
  unfold Rdiv. apply Rmult_le_pos; [exact Hnn | left; apply Rinv_0_lt_compat; exact Hln].
Qed.

Theorem multiInformationBits_pair_eq_mutualInformationBits (J : JointDist) :
  multiInformationBits [jd_hX J; jd_hY J] (jd_hXY J) = mutualInformationBits J.
Proof.
  unfold multiInformationBits, mutualInformationBits, mutualInformation.
  rewrite multiInformationNats_pair. reflexivity.
Qed.

Theorem physicalMultiInfoBits_pair_eq (J : JointDist) :
  physicalMultiInfoBits (physicalMultiInfoChannel_pair J) = mutualInformationBits J.
Proof.
  unfold physicalMultiInfoBits, physicalMultiInfoChannel_pair. simpl.
  exact (multiInformationBits_pair_eq_mutualInformationBits J).
Qed.

Theorem multiInformationBits_pair_product_zero (hX hY : R) :
  multiInformationBits [hX; hY] (jd_hXY (productJoint hX hY)) = 0.
Proof.
  apply multiInformationBits_zero. unfold listSum, productJoint. simpl. ring.
Qed.

Theorem globalCoordinationSaving_eq_pairwise (miBits T : R) :
  globalCoordinationSavingJoules miBits T = coordinationSavingJoules miBits T.
Proof. reflexivity. Qed.

Theorem coordinationSavingGlobal_linear (a multiInfoBits T : R) :
  coordinationSavingGlobalJoules (a * multiInfoBits) T =
    a * coordinationSavingGlobalJoules multiInfoBits T.
Proof. exact (coordinationSaving_linear a multiInfoBits T). Qed.

Theorem coordinationSavingGlobal_zero (T : R) :
  coordinationSavingGlobalJoules 0 T = 0.
Proof. exact (coordinationSaving_zero T). Qed.

Theorem coordinationSavingGlobal_physical_zero (T hX hY : R) :
  coordinationSavingGlobalJoules
    (physicalMultiInfoBits (mkPhysicalMultiInfoChannel [hX; hY] (jd_hXY (productJoint hX hY))))
    T = 0.
Proof.
  unfold physicalMultiInfoBits. simpl.
  rewrite multiInformationBits_pair_product_zero.
  exact (coordinationSavingGlobal_zero T).
Qed.

Theorem global_floor_pair_agrees (T : R) (J : JointDist) :
  coordinationSavingGlobalJoules (physicalMultiInfoBits (physicalMultiInfoChannel_pair J)) T =
    coordinationSavingJoules (mutualInformationBits J) T.
Proof.
  rewrite physicalMultiInfoBits_pair_eq. reflexivity.
Qed.

Theorem mkGlobalReport_saving (multiInfoBits T : R) :
  cr_savingJoules (mkGlobalReport multiInfoBits T) =
    coordinationSavingGlobalJoules multiInfoBits T.
Proof. reflexivity. Qed.

Theorem independent_minus_joint_eq_mi_delta (independent joint T : R) :
  independentMinusJointDelta independent joint T =
    coordinationSavingJoules (independent - joint) T.
Proof. unfold independentMinusJointDelta, coordinationSavingJoules. ring. Qed.

Theorem independent_minus_joint_zero_joint (independent T : R) :
  independentMinusJointDelta independent 0 T = coordinationSavingJoules independent T.
Proof. rewrite independent_minus_joint_eq_mi_delta, Rminus_0_r. reflexivity. Qed.

Theorem mkReport_saving (miBits T : R) :
  cr_savingJoules (mkReport miBits T) = coordinationSavingJoules miBits T.
Proof. reflexivity. Qed.

Theorem mkReport_mass_equiv (miBits T : R) :
  cr_massEquivalentKg (mkReport miBits T) = coordinationMassEquivalentKg miBits T.
Proof. reflexivity. Qed.

Theorem mkReport_fields (miBits T : R) :
  cr_mutualInfoBits (mkReport miBits T) = miBits /\
    cr_temperatureKelvin (mkReport miBits T) = T.
Proof. split; reflexivity. Qed.

Theorem mutualInformationBits_product_zero (hX hY : R) :
  mutualInformationBits (productJoint hX hY) = 0.
Proof.
  unfold mutualInformationBits, mutualInformation, productJoint. simpl.
  replace (hX + hY - (hX + hY)) with 0 by ring. lra.
Qed.

Theorem physicalMiBits_product_zero (hX hY : R) :
  physicalMiBits (mkPhysicalMiChannel (productJoint hX hY)) = 0.
Proof. exact (mutualInformationBits_product_zero hX hY). Qed.

Theorem coordinationSaving_physical_zero (T hX hY : R) :
  coordinationSavingJoules (physicalMiBits (mkPhysicalMiChannel (productJoint hX hY))) T = 0.
Proof. rewrite physicalMiBits_product_zero. exact (coordinationSaving_zero T). Qed.

Theorem coordinationSaving_nonneg (miBits T : R) (hmi : 0 <= miBits) (hT : 0 <= T) :
  0 <= coordinationSavingJoules miBits T.
Proof.
  unfold coordinationSavingJoules, landauerBitEnergy.
  pose proof kBoltzmannSI_pos as Hk. pose proof log_two_pos as Hl.
  apply Rmult_le_pos; [apply Rmult_le_pos; [apply Rmult_le_pos; lra | lra] | lra].
Qed.

Theorem coordinationSaving_pos (miBits T : R) (hmi : 0 < miBits) (hT : 0 < T) :
  0 < coordinationSavingJoules miBits T.
Proof.
  unfold coordinationSavingJoules, landauerBitEnergy.
  pose proof kBoltzmannSI_pos as Hk. pose proof log_two_pos as Hl.
  apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; lra | lra] | lra].
Qed.

Theorem zero_mi_zero_saving (T hX hY : R) :
  coordinationSavingJoules (mutualInformationBits (productJoint hX hY)) T = 0.
Proof. rewrite mutualInformationBits_product_zero. exact (coordinationSaving_zero T). Qed.

Theorem classical_measurement_floor_agrees (T : R) (J : JointDist) :
  measurementEnergyLowerBound T J =
    coordinationSavingJoules (mutualInformationBits J) T.
Proof.
  unfold measurementEnergyLowerBound, coordinationSavingJoules, mutualInformationBits,
    landauerBitEnergy, kB.
  pose proof log_two_pos as Hln.
  field. lra.
Qed.

Theorem physical_channel_floor_agrees (T : R) (ch : PhysicalMiChannel) :
  measurementEnergyLowerBound T (pmc_joint ch) =
    coordinationSavingJoules (physicalMiBits ch) T.
Proof. exact (classical_measurement_floor_agrees T (pmc_joint ch)). Qed.
