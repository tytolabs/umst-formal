-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

import Mathlib.Tactic

/-!
  # ThermalShift (`FORMAL-THERMAL-SHIFT-PRESERVES-PASSIVITY`)

  Time–temperature superposition (WLF / Arrhenius shift law):
  A positive shift factor `aT > 0` rescales every relaxation time `τ_i ↦ aT * τ_i`
  of a passive Prony solid (`E_i ≥ 0`, `τ_i ≥ 0`), preserving non-negative arm
  viscosity `η_i' = E_i * (τ_i * aT) ≥ 0` and non-negative Prony dissipation power
  `D' = ∑ E_i * (τ_i * aT) * r_i² ≥ 0`. A non-positive shift factor `aT ≤ 0` is
  refused via `ShiftResult.refused`.
-/

namespace UMST.ThermalShift

/-- Single Prony viscoelastic arm `(modulus E ≥ 0, relaxation time τ ≥ 0)`. -/
structure PronyArm where
  modulus : ℚ
  tau     : ℚ

/-- Typed outcome of applying a thermal shift factor `aT`. -/
inductive ShiftResult (α : Type) where
  | shifted (val : α)
  | refused
  deriving DecidableEq, Repr

/-- Arm viscosity `η = E * τ`. -/
def armViscosity (arm : PronyArm) : ℚ :=
  arm.modulus * arm.tau

/-- Rescale one Prony arm by shift factor `aT`: `τ ↦ τ * aT`. -/
def shiftArm (aT : ℚ) (arm : PronyArm) : PronyArm :=
  { modulus := arm.modulus, tau := arm.tau * aT }

/-- Checked thermal shift of a Prony arm list: admits iff `0 < aT`. -/
def applyThermalShift (aT : ℚ) (arms : List PronyArm) : ShiftResult (List PronyArm) :=
  if 0 < aT then ShiftResult.shifted (arms.map (shiftArm aT)) else ShiftResult.refused

/-- Arm dissipation power `E * τ * rate²`. -/
def armDissipation (arm : PronyArm) (rate : ℚ) : ℚ :=
  armViscosity arm * (rate * rate)

/-- Total Prony dissipation across a list of `(arm, rate)` pairs. -/
def pronyDissipation : List (PronyArm × ℚ) → ℚ
  | [] => 0
  | (arm, r) :: rest => armDissipation arm r + pronyDissipation rest

/-- **thermal_shift.arm_viscosity_nonneg**:
    A positive shift factor `aT > 0` preserves non-negative arm viscosity `E * (τ * aT) ≥ 0`. -/
theorem shift_arm_viscosity_nonneg (aT : ℚ) (arm : PronyArm)
    (haT : 0 < aT) (hE : 0 ≤ arm.modulus) (hTau : 0 ≤ arm.tau) :
    0 ≤ armViscosity (shiftArm aT arm) := by
  unfold armViscosity shiftArm
  have h1 : 0 ≤ arm.tau * aT := mul_nonneg hTau (le_of_lt haT)
  exact mul_nonneg hE h1

/-- **thermal_shift.arm_viscosity_scales**:
    Shifting an arm by `aT` scales its viscosity linearly: `η(shiftArm aT arm) = aT * η(arm)`. -/
theorem shift_arm_viscosity_scales (aT : ℚ) (arm : PronyArm) :
    armViscosity (shiftArm aT arm) = aT * armViscosity arm := by
  unfold armViscosity shiftArm
  ring

/-- **thermal_shift.prony_dissipation_nonneg**:
    Every passive Prony solid (`E_i ≥ 0`, `τ_i ≥ 0`) shifted by `aT > 0` has non-negative
    total dissipation power `D' ≥ 0` (preserving `SecondLaw` passivity). -/
theorem shift_prony_dissipation_nonneg (aT : ℚ) (haT : 0 < aT) :
    ∀ pairs : List (PronyArm × ℚ),
      (∀ p ∈ pairs, 0 ≤ p.1.modulus ∧ 0 ≤ p.1.tau) →
      0 ≤ pronyDissipation (pairs.map (fun p => (shiftArm aT p.1, p.2)))
  | [], _ => le_rfl
  | (arm, r) :: rest, hPass => by
    simp only [List.map_cons, pronyDissipation]
    have hHead := hPass (arm, r) (List.mem_cons_self _ _)
    have hVis : 0 ≤ armViscosity (shiftArm aT arm) :=
      shift_arm_viscosity_nonneg aT arm haT hHead.1 hHead.2
    have hSq : 0 ≤ r * r := mul_self_nonneg r
    have hDiss : 0 ≤ armDissipation (shiftArm aT arm) r := mul_nonneg hVis hSq
    have hTail : 0 ≤ pronyDissipation (rest.map (fun p => (shiftArm aT p.1, p.2))) :=
      shift_prony_dissipation_nonneg aT haT rest (fun p hp => hPass p (List.mem_cons_of_mem _ hp))
    linarith

/-- **thermal_shift.nonpositive_refused**:
    Any non-positive shift factor `aT ≤ 0` is refused by `applyThermalShift`. -/
theorem nonpositive_shift_refused (aT : ℚ) (arms : List PronyArm) (hLe : aT ≤ 0) :
    applyThermalShift aT arms = ShiftResult.refused := by
  unfold applyThermalShift
  have hNot : ¬ (0 < aT) := not_lt.mpr hLe
  simp [hNot]

end UMST.ThermalShift
