-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
/-
  UMST-Formal: Coordination/CooperationSaving.lean

  Cooperation saving derived from the erase case of the one predicate `UMST.ProcessFamily.SecondLaw`
  (discharging `OpenObligation.joint_erasure_sub_additive` of `CoordinationCost.lean` and supplying
  the proved foundations for `umst-arcs/src/coordination_meter.rs`, FFU groups, and Kanal Obligation #2).

  * `flattenJoint` flattens a finite joint distribution `J : JointDist n m` onto `ProbDist (n * m)`
    via `finProdFinEquiv.symm`, preserving Shannon entropy (`shannonEntropy_flattenJoint`).
  * `joint_erasure_sub_additive`: `jointEntropy J ≤ shannonEntropy (marginalX J) + shannonEntropy (marginalY J)`.
  * `glued_floor_saving`: at bath temperature `T > 0`, the glued erasure floor equals the separate sum
    minus `k_B T I(A; B)`, with the saving lying in `[0, k_B T min(H(A), H(B))]`.
  * `coordinationSaving_secondLaw`: for any separate and glued erasures obeying `SecondLaw (.erase _)`,
    `k_B W_A + k_B W_B - k_B W_AB ≤ excess_A + excess_B + k_B T I(A; B)` (no free lunch: no group saves
    more than its shared information and separate excesses pay for).
  * `cooperation_amortised`: exchanging `b` bits costs at least `b k_B T ln 2` (and `b k_B T ln2Lower`
    via `UnfoldTermination.erase_spend_ge_enclosure`); over `n` uses reusing `I` bits, the net saving is
    `k_B T ln 2 · (n I - b)`, positive iff `b < n I`, and non-positive for a single use when `I ≤ b`.

  Zero unproved obligations.
-/

import Process
import InfoTheory
import ConditionalInformation
import CostOfInformation
import UnfoldTermination

open Real Finset UMST UMST.LandauerLaw UMST.ProcessFamily UMST.InfoTheory UMST.InfoTheory.JointDist
open UMST.ConditionalInformation UMST.CostOfInformation UMST.UnfoldTermination

namespace UMST.Coordination.CooperationSaving

variable {n m : ℕ}

/-- Swap the two factors of a finite joint distribution. -/
noncomputable def swapJoint (J : JointDist n m) : JointDist m n where
  mass ji := J.mass (ji.2, ji.1)
  nonneg := fun ji => J.nonneg (ji.2, ji.1)
  sumOne := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, ← Fintype.sum_prod_type]
    exact J.sumOne

private theorem swapJoint_marginalX (J : JointDist n m) :
    marginalX (swapJoint J) = marginalY J :=
  ProbDist.ext_mass (funext fun _ => rfl)

private theorem swapJoint_marginalY (J : JointDist n m) :
    marginalY (swapJoint J) = marginalX J :=
  ProbDist.ext_mass (funext fun _ => rfl)

private theorem swapJoint_entropy (J : JointDist n m) :
    jointEntropy (swapJoint J) = jointEntropy J := by
  unfold jointEntropy swapJoint
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  dsimp
  exact (Fintype.sum_prod_type (fun xy => J.mass xy * log (J.mass xy))).symm

private theorem swapJoint_mutualInformation (J : JointDist n m) :
    mutualInformation (swapJoint J) = mutualInformation J := by
  unfold mutualInformation
  rw [swapJoint_marginalX, swapJoint_marginalY, swapJoint_entropy]
  ring

/-- Symmetric upper bound: `I(A; B) ≤ H(B)`. -/
theorem mutualInformation_le_entropyY (J : JointDist n m) :
    mutualInformation J ≤ shannonEntropy (marginalY J) := by
  rw [← swapJoint_mutualInformation J, ← swapJoint_marginalX J]
  exact mutualInformation_le_entropy (swapJoint J)

/-- Flatten a finite joint distribution on `Fin n × Fin m` to a `ProbDist (n * m)` via `finProdFinEquiv.symm`. -/
noncomputable def flattenJoint (J : JointDist n m) : ProbDist (n * m) where
  mass k := J.mass (finProdFinEquiv.symm k)
  nonneg := fun k => J.nonneg (finProdFinEquiv.symm k)
  sumOne := by
    rw [Equiv.sum_comp finProdFinEquiv.symm (fun xy => J.mass xy)]
    exact J.sumOne

/-- Flattening preserves Shannon entropy: `H(flattenJoint J) = H(A, B)`. -/
theorem shannonEntropy_flattenJoint (J : JointDist n m) :
    shannonEntropy (flattenJoint J) = jointEntropy J := by
  unfold shannonEntropy jointEntropy flattenJoint
  congr 1
  exact Equiv.sum_comp finProdFinEquiv.symm (fun xy => J.mass xy * log (J.mass xy))

/-- Classical subadditivity: `H(A, B) ≤ H(A) + H(B)`, discharging `joint_erasure_sub_additive`. -/
theorem joint_erasure_sub_additive (J : JointDist n m) :
    jointEntropy J ≤ shannonEntropy (marginalX J) + shannonEntropy (marginalY J) := by
  have hmi := mutualInformation_nonneg J
  unfold mutualInformation at hmi
  linarith

/-- Separate erasure Landauer floor for records `A` and `B` at temperature `T` (joules). -/
noncomputable def separateFloor (T : ℝ) (J : JointDist n m) : ℝ :=
  kB * T * (shannonEntropy (marginalX J) + shannonEntropy (marginalY J))

/-- Glued erasure Landauer floor for the joint record `(A, B)` at temperature `T` (joules). -/
noncomputable def gluedFloor (T : ℝ) (J : JointDist n m) : ℝ :=
  kB * T * jointEntropy J

/-- Cooperation floor saving at temperature `T` (joules): `k_B T I(A; B)`. -/
noncomputable def savingFloor (T : ℝ) (J : JointDist n m) : ℝ :=
  kB * T * mutualInformation J

/-- **Positive saving iff shared information**: at `T > 0`, `0 < savingFloor T J ↔ 0 < I(A; B)`. -/
theorem savingFloor_pos_iff (T : ℝ) (hT : 0 < T) (J : JointDist n m) :
    0 < savingFloor T J ↔ 0 < mutualInformation J := by
  unfold savingFloor
  exact mul_pos_iff_of_pos_left (mul_pos kB_pos hT)

/-- **Glued floor saving** (`coordination.glued_floor_saving`): the least work the erase case admits
    for erasing the glued record `(A, B)` is the separate sum minus `k_B T I(A; B)`, and the saving
    lies in `[0, k_B T min(H(A), H(B))]`. -/
theorem glued_floor_saving (T : ℝ) (hT : 0 < T) (J : JointDist n m) :
    gluedFloor T J = separateFloor T J - savingFloor T J ∧
      0 ≤ savingFloor T J ∧
      savingFloor T J ≤ kB * T * min (shannonEntropy (marginalX J)) (shannonEntropy (marginalY J)) := by
  have hkT : 0 < kB * T := mul_pos kB_pos hT
  refine ⟨?_, ?_, ?_⟩
  · unfold gluedFloor separateFloor savingFloor mutualInformation
    ring
  · unfold savingFloor
    exact mul_nonneg hkT.le (mutualInformation_nonneg J)
  · unfold savingFloor
    apply mul_le_mul_of_nonneg_left _ hkT.le
    exact le_min (mutualInformation_le_entropy J) (mutualInformation_le_entropyY J)

/-- **Joint erasure second law**: erasing the flattened joint distribution `(A, B)` to a point under
    `SecondLaw (.erase _)` dissipates at least `gluedFloor bath.bathTemp.val J` joules. -/
theorem joint_erasure_secondLaw (bath : HeatBath) (W_AB : ℝ) (hn : 0 < n) (hm : 0 < m)
    (J : JointDist n m)
    (hAB : SecondLaw (.erase ⟨bath, W_AB⟩)
      (.transformation (flattenJoint J) (diracDist (⟨0, Nat.mul_pos hn hm⟩ : Fin (n * m))))) :
    gluedFloor bath.bathTemp.val J ≤ kB * W_AB := by
  have hc := entropyDrop_joules_le bath W_AB (flattenJoint J) (diracDist ⟨0, Nat.mul_pos hn hm⟩) hAB
  rw [shannonEntropy_flattenJoint, diracEntropy_zero (Nat.mul_pos hn hm)] at hc
  unfold gluedFloor
  linarith

/-- **Coordination saving from the erase case** (`coordination.coordinationSaving_secondLaw`):
    for any separate erasures of `A` and `B` and glued erasure of `(A, B)` obeying `SecondLaw (.erase _)`
    at the same bath, `k_B W_A + k_B W_B - k_B W_AB ≤ excess_A + excess_B + k_B T I(A; B)`, where both
    separate excesses are non-negative. No group saves more than its shared information pays for. -/
theorem coordinationSaving_secondLaw (bath : HeatBath) (W_A W_B W_AB : ℝ)
    (hn : 0 < n) (hm : 0 < m) (J : JointDist n m)
    (hA : SecondLaw (.erase ⟨bath, W_A⟩)
      (.transformation (marginalX J) (diracDist (⟨0, hn⟩ : Fin n))))
    (hB : SecondLaw (.erase ⟨bath, W_B⟩)
      (.transformation (marginalY J) (diracDist (⟨0, hm⟩ : Fin m))))
    (hAB : SecondLaw (.erase ⟨bath, W_AB⟩)
      (.transformation (flattenJoint J) (diracDist (⟨0, Nat.mul_pos hn hm⟩ : Fin (n * m))))) :
    let T := bath.bathTemp.val
    let excessA := kB * W_A - kB * T * shannonEntropy (marginalX J)
    let excessB := kB * W_B - kB * T * shannonEntropy (marginalY J)
    0 ≤ excessA ∧ 0 ≤ excessB ∧
      kB * W_A + kB * W_B - kB * W_AB ≤ excessA + excessB + savingFloor T J := by
  have hcA := entropyDrop_joules_le bath W_A (marginalX J) (diracDist ⟨0, hn⟩) hA
  rw [diracEntropy_zero hn] at hcA
  have hcB := entropyDrop_joules_le bath W_B (marginalY J) (diracDist ⟨0, hm⟩) hB
  rw [diracEntropy_zero hm] at hcB
  have hcAB := joint_erasure_secondLaw bath W_AB hn hm J hAB
  unfold gluedFloor savingFloor mutualInformation at *
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Net cooperation saving over `n` uses reusing `I` bits after paying to exchange `b` bits at bit
    energy `e` (joules per bit). -/
def netCooperationSaving (e : ℝ) (uses : ℕ) (sharedBits exchangedBits : ℝ) : ℝ :=
  (uses : ℝ) * (sharedBits * e) - exchangedBits * e

/-- **Amortised cooperation** (`coordination.cooperation_amortised`): at any positive bit energy
    `e > 0` (such as `k_B T ln 2` or the rational lower enclosure `k_B T ln2Lower`), the net saving
    over `uses` reuses of `sharedBits` after exchanging `exchangedBits` equals `e * (uses * I - b)`,
    is strictly positive iff `b < uses * I`, and is non-positive on a single use whenever `I ≤ b`
    (data processing: a correlation created and used once saves nothing net). -/
theorem cooperation_amortised (e : ℝ) (he : 0 < e) (uses : ℕ) (sharedBits exchangedBits : ℝ) :
    netCooperationSaving e uses sharedBits exchangedBits =
        e * ((uses : ℝ) * sharedBits - exchangedBits) ∧
      (0 < netCooperationSaving e uses sharedBits exchangedBits ↔
        exchangedBits < (uses : ℝ) * sharedBits) ∧
      (uses = 1 → sharedBits ≤ exchangedBits →
        netCooperationSaving e uses sharedBits exchangedBits ≤ 0) := by
  have heq : netCooperationSaving e uses sharedBits exchangedBits =
      e * ((uses : ℝ) * sharedBits - exchangedBits) := by
    unfold netCooperationSaving
    ring
  refine ⟨heq, ?_, ?_⟩
  · rw [heq, mul_pos_iff_of_pos_left he]
    constructor <;> intro h <;> linarith
  · intro hu hle
    rw [heq, hu]
    have : (1 : ℝ) * sharedBits - exchangedBits ≤ 0 := by linarith
    have hmul : e * ((1 : ℝ) * sharedBits - exchangedBits) ≤ e * 0 :=
      mul_le_mul_of_nonneg_left this he.le
    simpa using hmul

/-- **Exchange cost enclosed from below**: erasing an exchanged message of `b` bits under `SecondLaw`
    costs at least `b * (k_B T ln2Lower)` joules (composing `UnfoldTermination.erase_spend_ge_enclosure`). -/
theorem exchange_cost_ge_enclosure (bath : HeatBath) (W : ℝ) (b : ℕ)
    (h : SecondLaw (.erase ⟨bath, W⟩)
      (.transformation (uniformDist (2 ^ b) (pow_pos two_pos b)) (diracDist (0 : Fin (2 ^ b))))) :
    (b : ℝ) * (kB * bath.bathTemp.val * (ln2Lower : ℝ)) ≤ kB * W :=
  erase_spend_ge_enclosure bath W b b le_rfl h

end UMST.Coordination.CooperationSaving
