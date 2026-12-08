-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
/-
  UMST-Formal: Core/RealBridge.lean

  General rational-to-real transfer of certificates into the single `SecondLaw` predicate
  (`FORMAL-RATIONAL-CERTIFICATE-TRANSFERS-TO-THE-REAL-LAW`), generalising the cement-only
  bridge of `Concrete/SecondLaw.lean` to EVERY rational carrier `S` with `[ThermodynamicSystem ℚ S]`:

  * `coreAdmissible_iff_secondLaw_generic`: for any rational carrier `S`, `toReal` is an order
    embedding (`Rat.cast_le`, `Rat.cast_abs`) so `CoreAdmissible ℚ S old new ↔ SecondLaw .transition`.
  * `cand_secondLaw_generic`: every `Excitement.Cand (K := ℚ) src` over any `[AdmissibleSystem ℚ S]`
    transfers to `SecondLaw .transition` over `ℝ`.
  * `erase_cert_sound`: a rational spend meeting the upper `ln 2` enclosure (`bits * T * ln2Upper ≤ W`)
    certifies `SecondLaw (.erase _)` over `ℝ` via `UnfoldTermination.log_two_mem_enclosure`.
  * `erase_cert_refutes`: a rational spend strictly below the lower `ln 2` enclosure
    (`W < bits * T * ln2Lower`) refutes `SecondLaw (.erase _)` over `ℝ`.
  * `feedback_cert_sound`: a rational certificate `extWork ≤ -dF + kB_q * T * I_lo` with
    `I_lo ≤ mutualInformation J` certifies `SecondLaw (.measureFeedback _) (.feedback J)` over `ℝ`.

  Zero unproved obligations.
-/

import Process
import Excitement
import CostOfInformation
import UnfoldTermination
import Constants.SI

open Real UMST.Core UMST.Real UMST.ProcessFamily UMST.InfoTheory UMST.InfoTheory.JointDist
open UMST.LandauerLaw UMST.CostOfInformation UMST.UnfoldTermination

namespace UMST.Core.RealBridge

/-- Generic cast from any rational thermodynamic carrier `S` into `RealThermodynamicState`. -/
noncomputable def toReal {S : Type} [ThermodynamicSystem ℚ S] (s : S) : RealThermodynamicState :=
  ⟨(ThermodynamicSystem.density (K := ℚ) s : ℝ),
   (ThermodynamicSystem.freeEnergy (K := ℚ) s : ℝ)⟩

/-- **Generic transition bridge** (`real_bridge.coreAdmissible_iff_secondLaw`):
    for EVERY rational carrier `S`, `CoreAdmissible ℚ S` is equivalent to `SecondLaw .transition`
    over `ℝ` via the order embedding `toReal`. -/
theorem coreAdmissible_iff_secondLaw_generic {S : Type} [ThermodynamicSystem ℚ S] (old new : S) :
    CoreAdmissible ℚ S old new ↔
      SecondLaw .transition (.thermodynamic (toReal old) (toReal new)) := by
  show CoreAdmissible ℚ S old new ↔
    CoreAdmissible ℝ RealThermodynamicState (toReal old) (toReal new)
  rw [coreAdmissible_iff_mass_dissip, coreAdmissible_iff_mass_dissip]
  have hm :
      (|(ThermodynamicSystem.density (K := ℚ) new : ℝ) -
          (ThermodynamicSystem.density (K := ℚ) old : ℝ)| ≤ (100 : ℝ)) ↔
        |ThermodynamicSystem.density (K := ℚ) new -
          ThermodynamicSystem.density (K := ℚ) old| ≤ (100 : ℚ) := by
    rw [← Rat.cast_sub, ← Rat.cast_abs,
      show (100 : ℝ) = ((100 : ℚ) : ℝ) by norm_num, Rat.cast_le]
  simp only [CoreMassCond, CoreDissipCond, toReal]
  exact and_congr (by simpa [δMass] using hm.symm) (Rat.cast_le).symm

/-- **Generic selection-candidate bridge** (`real_bridge.cand_secondLaw`):
    every admissible candidate of `Excitement.select` over ANY rational carrier `S`
    whose admissibility refines `CoreAdmissible ℚ S` obeys `SecondLaw .transition` over `ℝ`. -/
theorem cand_secondLaw_generic {S : Type} [ThermodynamicSystem ℚ S] [AdmissibleSystem ℚ S]
    (hcore : ∀ a b : S, Admissible a b → CoreAdmissible ℚ S a b)
    {src : S} (c : UMST.Excitement.Cand (K := ℚ) src) :
    SecondLaw .transition (.thermodynamic (toReal src) (toReal c.tgt)) :=
  (coreAdmissible_iff_secondLaw_generic src c.tgt).1 (hcore src c.tgt c.step)

/-- **Rational erase-case soundness** (`real_bridge.erase_cert_sound`):
    a rational spend `W_q` at least `bits * T_q * logTwoEnclosureUpper` certifies `SecondLaw (.erase _)`
    for erasing `bits` uniform bits at temperature `T_q > 0`. -/
theorem erase_cert_sound (T_q W_q : ℚ) (hT : (0 : ℚ) < T_q) (bits : ℕ)
    (hcert : (bits : ℚ) * T_q * UMST.Constants.SI.logTwoEnclosureUpper ≤ W_q) :
    let hTr : (0 : ℝ) < (T_q : ℝ) := by exact_mod_cast hT
    SecondLaw (.erase ⟨⟨⟨(T_q : ℝ), hTr⟩⟩, (W_q : ℝ)⟩)
      (.transformation (uniformDist (2 ^ bits) (pow_pos two_pos bits))
        (diracDist (0 : Fin (2 ^ bits)))) := by
  intro hTr
  show shannonEntropy (uniformDist (2 ^ bits) (pow_pos two_pos bits)) -
      shannonEntropy (diracDist (0 : Fin (2 ^ bits))) ≤ (W_q : ℝ) / (T_q : ℝ)
  rw [shannonEntropy_uniform (2 ^ bits) (pow_pos two_pos bits),
    diracEntropy_zero (pow_pos two_pos bits), sub_zero]
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [le_div_iff₀ hTr]
  have hcertR :
      ((bits : ℝ) * (T_q : ℝ) * ((UMST.Constants.SI.logTwoEnclosureUpper : ℚ) : ℝ)) ≤ (W_q : ℝ) := by
    exact_mod_cast hcert
  have hlog : log 2 < ((UMST.Constants.SI.logTwoEnclosureUpper : ℚ) : ℝ) :=
    log_two_mem_enclosure.2
  have hmul : (bits : ℝ) * log 2 * (T_q : ℝ) ≤
      (bits : ℝ) * (T_q : ℝ) * ((UMST.Constants.SI.logTwoEnclosureUpper : ℚ) : ℝ) := by
    have hbt : (0 : ℝ) ≤ (bits : ℝ) * (T_q : ℝ) := mul_nonneg (Nat.cast_nonneg bits) hTr.le
    have h1 := mul_le_mul_of_nonneg_left hlog.le hbt
    linarith
  linarith

/-- **Rational erase-case refutation** (`real_bridge.erase_cert_refutes`):
    a rational spend `W_q` strictly below `bits * T_q * logTwoEnclosureLower` refutes
    `SecondLaw (.erase _)` for erasing `bits` uniform bits at temperature `T_q > 0`. -/
theorem erase_cert_refutes (T_q W_q : ℚ) (hT : (0 : ℚ) < T_q) (bits : ℕ) (hbits : 0 < bits)
    (href : W_q < (bits : ℚ) * T_q * UMST.Constants.SI.logTwoEnclosureLower) :
    let hTr : (0 : ℝ) < (T_q : ℝ) := by exact_mod_cast hT
    ¬ SecondLaw (.erase ⟨⟨⟨(T_q : ℝ), hTr⟩⟩, (W_q : ℝ)⟩)
        (.transformation (uniformDist (2 ^ bits) (pow_pos two_pos bits))
          (diracDist (0 : Fin (2 ^ bits)))) := by
  intro hTr hsl
  have hbound := erase_spend_ge_enclosure ⟨⟨(T_q : ℝ), hTr⟩⟩ (W_q : ℝ) bits bits le_rfl hsl
  have hrefR :
      (W_q : ℝ) < (bits : ℝ) * (T_q : ℝ) * ((UMST.Constants.SI.logTwoEnclosureLower : ℚ) : ℝ) := by
    exact_mod_cast href
  have hmul : kB * (W_q : ℝ) <
      kB * ((bits : ℝ) * (T_q : ℝ) * ((UMST.Constants.SI.logTwoEnclosureLower : ℚ) : ℝ)) :=
    mul_lt_mul_of_pos_left hrefR kB_pos
  have heq : (bits : ℝ) * (kB * (T_q : ℝ) * ((ln2Lower : ℚ) : ℝ)) =
      kB * ((bits : ℝ) * (T_q : ℝ) * ((UMST.Constants.SI.logTwoEnclosureLower : ℚ) : ℝ)) := by
    unfold ln2Lower; ring
  have _ := hbits
  linarith

/-- **Rational measureFeedback bridge** (`real_bridge.feedback_cert_sound`):
    a rational certificate `extWork_q ≤ -dF_q + kBoltzmann * T_q * I_lo_q` with `I_lo_q` enclosing
    `mutualInformation J` from below transfers to `SecondLaw (.measureFeedback _) (.feedback J)`. -/
theorem feedback_cert_sound {n m : ℕ} (T_q extWork_q dF_q I_lo_q : ℚ) (hT : (0 : ℚ) < T_q)
    (J : JointDist n m)
    (hI : (I_lo_q : ℝ) ≤ mutualInformation J)
    (hcert : extWork_q ≤ -dF_q + UMST.Constants.SI.boltzmann * T_q * I_lo_q) :
    let hTr : (0 : ℝ) < (T_q : ℝ) := by exact_mod_cast hT
    SecondLaw (.measureFeedback ⟨⟨⟨(T_q : ℝ), hTr⟩⟩, (extWork_q : ℝ), (dF_q : ℝ)⟩) (.feedback J) := by
  intro hTr
  show (extWork_q : ℝ) ≤ -(dF_q : ℝ) + kB * (T_q : ℝ) * mutualInformation J
  have hcertR :
      (extWork_q : ℝ) ≤ -(dF_q : ℝ) +
        ((UMST.Constants.SI.boltzmann : ℚ) : ℝ) * (T_q : ℝ) * (I_lo_q : ℝ) := by
    exact_mod_cast hcert
  have hkB : ((UMST.Constants.SI.boltzmann : ℚ) : ℝ) = kB := by
    norm_num [UMST.Constants.SI.boltzmann, kB]
  rw [hkB] at hcertR
  have hkT : 0 < kB * (T_q : ℝ) := mul_pos kB_pos hTr
  have hmul : kB * (T_q : ℝ) * (I_lo_q : ℝ) ≤ kB * (T_q : ℝ) * mutualInformation J :=
    mul_le_mul_of_nonneg_left hI hkT.le
  linarith

/-- **Joint free energy cast compatibility** (`real_bridge.jointFreeEnergy_toReal`):
    casting rational `U - T * S - 1 * T * I` into `ℝ` agrees with computing the same formula over `ℝ`. -/
theorem jointFreeEnergy_toReal (U T S I : ℚ) :
    ((U - T * S - (1 : ℚ) * T * I : ℚ) : ℝ) =
      (U : ℝ) - (T : ℝ) * (S : ℝ) - (1 : ℝ) * (T : ℝ) * (I : ℝ) := by
  push_cast
  ring

end UMST.Core.RealBridge
