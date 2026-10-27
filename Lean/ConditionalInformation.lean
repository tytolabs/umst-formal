-- SPDX-FileCopyrightText: 2026 Santhosh Shyamsundar and Santosh Prabhu Shenbagamoorthy
-- SPDX-License-Identifier: Apache-2.0
/-
  UMST-Formal: ConditionalInformation.lean

  Conditional mutual information on finite joint distributions, composed from the classical data-processing
  inequality `ClassicalDPI.mutualInformation_summary_le`. A history `(Y₁, Y₂)` is one alphabet `Fin (a * b)` through
  `finProdFinEquiv`; `earlier` reads its first record `Y₁`.

  * `I(X; Y) ≥ 0` on finite alphabets (`mutualInformation_nonneg`): the summary of `Y` to one point carries no
    information, and the inequality does the rest;
  * the chain rule `I(X; Y₁, Y₂) = I(X; Y₁) + I(X; Y₂ | Y₁)` with `I(X; Y₂ | Y₁) = H(X,Y₁) + H(Y₁,Y₂) - H(Y₁) - H(X,Y₁,Y₂)`
    (`chain_rule`) and `I(X; Y₂ | Y₁) ≥ 0` (`conditionalMutualInformation_nonneg`);
  * a readout `Y₂ = g(Y₁)` of an earlier record carries `I(X; Y₂ | Y₁) = 0` (`readout_conditional_zero`): a re-read of
    known state adds no information;
  * the information a history carries about `X` is at most `H(X)` (`mutualInformation_le_entropy`), however many
    readouts it holds;
  * a cyclic prediction turn against a product joint admits no work (`turn_product_cyclic_work_nonpos`), from
    `PredictionFeedback.turn_cyclic_work_le`, `InfoTheory.mutualInformation_product_zero` and
    `ClassicalMeasurementCost.zero_info_zero_energy`.

  Zero `axiom`, zero `sorry`.
-/

import ClassicalDPI
import PredictionFeedback
import ClassicalMeasurementCost

open Real Finset UMST UMST.LandauerLaw UMST.InfoTheory UMST.InfoTheory.JointDist UMST.ClassicalDPI

namespace UMST.ConditionalInformation

variable {n a b : ℕ}

/-- Mutual information reads only the mass of a joint. -/
theorem mutualInformation_congr {k : ℕ} {J K : JointDist n k} (h : J.mass = K.mass) :
    mutualInformation J = mutualInformation K := by
  cases J; cases K; simp only at h; subst h; rfl

/-- **`I(X; Y) ≥ 0` on finite alphabets**: the summary of `Y` to one point carries no information about `X`, and the
    data-processing inequality bounds it by `I(X; Y)`. -/
theorem mutualInformation_nonneg {m : ℕ} (J : JointDist n m) : 0 ≤ mutualInformation J := by
  have hpoint : mutualInformation (summary J (fun _ => (0 : Fin 1))) = 0 := by
    rw [mutualInformation_eq_add_colSum]
    have hcol : column (summary J (fun _ => (0 : Fin 1))) 0 = (marginalX J).mass := by
      funext i
      simp [column, summary, marginalX]
    have hX : (marginalX (summary J (fun _ => (0 : Fin 1)))).mass = (marginalX J).mass :=
      marginalX_summary J _
    simp only [Fin.sum_univ_one, hcol, colFun, φ]
    have hsum : ∑ i, (marginalX J).mass i = 1 := (marginalX J).sumOne
    rw [hsum]
    unfold shannonEntropy
    rw [hX]
    simp
  have := mutualInformation_summary_le J (fun _ => (0 : Fin 1))
  linarith

/-- The first record of a history `(Y₁, Y₂)`. -/
def earlier (y : Fin (a * b)) : Fin a := (finProdFinEquiv.symm y).1

/-- The joint of `X` and the earlier record `Y₁`. -/
noncomputable def earlierJoint (J : JointDist n (a * b)) : JointDist n a := summary J earlier

/-- `I(X; Y₂ | Y₁) = H(X, Y₁) + H(Y₁, Y₂) - H(Y₁) - H(X, Y₁, Y₂)`. -/
noncomputable def conditionalMutualInformation (J : JointDist n (a * b)) : ℝ :=
  jointEntropy (earlierJoint J) + shannonEntropy (marginalY J) - shannonEntropy (marginalY (earlierJoint J)) -
    jointEntropy J

/-- **The chain rule**: `I(X; Y₁, Y₂) = I(X; Y₁) + I(X; Y₂ | Y₁)`. -/
theorem chain_rule (J : JointDist n (a * b)) :
    mutualInformation J = mutualInformation (earlierJoint J) + conditionalMutualInformation J := by
  have hX : shannonEntropy (marginalX (earlierJoint J)) = shannonEntropy (marginalX J) := by
    unfold shannonEntropy earlierJoint; rw [marginalX_summary]
  unfold mutualInformation conditionalMutualInformation
  rw [hX]
  ring

/-- **`I(X; Y₂ | Y₁) ≥ 0`**: by the chain rule it is `I(X; Y₁, Y₂) - I(X; Y₁)`, and `Y₁` is a summary of the history. -/
theorem conditionalMutualInformation_nonneg (J : JointDist n (a * b)) : 0 ≤ conditionalMutualInformation J := by
  have hc := chain_rule J
  have hd := mutualInformation_summary_le J earlier
  unfold earlierJoint at hc
  linarith

/-- The history whose second record is the readout `g` of the first: `(Y₁, g Y₁)`. -/
def withReadout (g : Fin a → Fin b) (y₁ : Fin a) : Fin (a * b) := finProdFinEquiv (y₁, g y₁)

theorem earlier_withReadout (g : Fin a → Fin b) (y₁ : Fin a) : earlier (withReadout g y₁) = y₁ := by
  simp [earlier, withReadout]

/-- Reading the earlier record of a history built by a readout gives the record back. -/
theorem earlierJoint_readout_mass (K : JointDist n a) (g : Fin a → Fin b) :
    (earlierJoint (summary K (withReadout g))).mass = K.mass := by
  funext xc
  obtain ⟨x, c⟩ := xc
  simp only [earlierJoint, summary, Finset.sum_filter]
  calc (∑ y : Fin (a * b), if earlier y = c then
          ∑ y₁ : Fin a, (if withReadout g y₁ = y then K.mass (x, y₁) else 0) else 0)
      = ∑ y : Fin (a * b), ∑ y₁ : Fin a,
          (if withReadout g y₁ = y then (if earlier y = c then K.mass (x, y₁) else 0) else 0) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs with h <;> simp [h]
    _ = ∑ y₁ : Fin a, ∑ y : Fin (a * b),
          (if withReadout g y₁ = y then (if earlier y = c then K.mass (x, y₁) else 0) else 0) :=
        Finset.sum_comm
    _ = ∑ y₁ : Fin a, (if y₁ = c then K.mass (x, y₁) else 0) := by
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.sum_ite_eq]
        simp [earlier_withReadout]
    _ = K.mass (x, c) := by simp

/-- **A readout of an earlier record adds no information**: for a history `(Y₁, g Y₁)`, `I(X; Y₂ | Y₁) = 0`. -/
theorem readout_conditional_zero (K : JointDist n a) (g : Fin a → Fin b) :
    conditionalMutualInformation (summary K (withReadout g)) = 0 := by
  have hc := chain_rule (summary K (withReadout g))
  have hback : mutualInformation (earlierJoint (summary K (withReadout g))) = mutualInformation K :=
    mutualInformation_congr (earlierJoint_readout_mass K g)
  have hle := mutualInformation_summary_le K (withReadout g)
  have hnn := conditionalMutualInformation_nonneg (summary K (withReadout g))
  linarith

/-- **The information a history carries about `X` is at most `H(X)`**: `H(Y) ≤ H(X, Y)`, each joint mass being at most
    its column's mass. -/
theorem mutualInformation_le_entropy {m : ℕ} (J : JointDist n m) :
    mutualInformation J ≤ shannonEntropy (marginalX J) := by
  have hterm : ∀ i : Fin n, ∀ j : Fin m,
      J.mass (i, j) * log (J.mass (i, j)) ≤ J.mass (i, j) * log ((marginalY J).mass j) := by
    intro i j
    rcases (J.nonneg (i, j)).lt_or_eq with hpos | hzero
    · have hle : J.mass (i, j) ≤ (marginalY J).mass j := by
        simp only [marginalY]
        exact Finset.single_le_sum (fun i' _ => J.nonneg (i', j)) (Finset.mem_univ i)
      exact mul_le_mul_of_nonneg_left (log_le_log hpos hle) hpos.le
    · rw [← hzero]; simp
  have hY : ∑ j : Fin m, (marginalY J).mass j * log ((marginalY J).mass j) =
      ∑ i : Fin n, ∑ j : Fin m, J.mass (i, j) * log ((marginalY J).mass j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [marginalY]
    rw [Finset.sum_mul]
  have hsum : ∑ i : Fin n, ∑ j : Fin m, J.mass (i, j) * log (J.mass (i, j)) ≤
      ∑ i : Fin n, ∑ j : Fin m, J.mass (i, j) * log ((marginalY J).mass j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
  unfold mutualInformation jointEntropy shannonEntropy
  rw [Fintype.sum_prod_type]
  unfold shannonEntropy at hY
  linarith [hY]

/-- **A cyclic turn against a product joint admits no work**: a prediction independent of the outcome carries
    `I = 0`, so its measurement energy bound is `0` and a cyclic admissible turn extracts at most `0`. -/
theorem turn_product_cyclic_work_nonpos (t : PredictionFeedback.Turn) (p : ProbDist t.n) (q : ProbDist t.m)
    (hj : t.joint = productJoint p q) (h : t.Admissible) (hF : t.deltaFreeEnergy = 0) : t.extWork ≤ 0 := by
  have hw := PredictionFeedback.turn_cyclic_work_le t h hF
  have hE := ClassicalMeasurementCost.zero_info_zero_energy t.bath.bathTemp.val p q
  unfold ClassicalMeasurementCost.measurementEnergyLowerBound at hE
  rw [hj] at hw
  nlinarith [hw, hE]

end UMST.ConditionalInformation
