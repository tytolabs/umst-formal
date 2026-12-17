-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

import Mathlib.Tactic

/-!
  # Fatigue (`FORMAL-FATIGUE`)

  Palmgren–Miner linear damage accumulation and Paris crack-growth law as passive
  `SecondLaw` steps (instantiated by `CARTRIDGE-FATIGUE-MINER` and shell/sandwich
  bond-line crack growth):
  1. `miner_accumulation_monotone`: adding `n ≥ 0` cycles at fatigue life `N > 0`
     produces non-negative damage increment `n / N ≥ 0` (`D ≤ D + n / N`).
  2. `miner_rupture_refused`: once accumulated damage reaches or exceeds `1`,
     `minerAdmissible` returns `MinerVerdict.ruptured`.
  3. `paris_growth_monotone`: under the Paris law `da/dN = C * (ΔK)^m` with
     `C ≥ 0`, `ΔK ≥ 0`, `dN ≥ 0`, crack length is non-decreasing (`a ≤ a'`),
     giving non-negative fracture dissipation (`SecondLaw` passive step).
-/

namespace UMST.Fatigue

/-- Typed verdict for Palmgren–Miner accumulated damage. -/
inductive MinerVerdict where
  | intact
  | ruptured
  deriving DecidableEq, Repr

/-- Miner damage update `D' = D + n / N`. -/
def minerStep (d n nLife : ℚ) : ℚ :=
  d + n / nLife

/-- Checked Miner verdict: intact iff `d < 1`, ruptured iff `1 ≤ d`. -/
def minerVerdict (d : ℚ) : MinerVerdict :=
  if d < 1 then MinerVerdict.intact else MinerVerdict.ruptured

/-- Paris crack-growth step `a' = a + dN * C * (ΔK)^m`. -/
def parisStep (a dN c deltaK : ℚ) (m : ℕ) : ℚ :=
  a + dN * c * deltaK ^ m

/-- **fatigue.miner_accumulation_monotone**:
    Palmgren–Miner accumulation is monotone (`d ≤ minerStep d n nLife`) with
    non-negative dissipation increment `0 ≤ n / nLife`. -/
theorem miner_accumulation_monotone (d n nLife : ℚ)
    (hn : 0 ≤ n) (hLife : 0 < nLife) :
    d ≤ minerStep d n nLife ∧ 0 ≤ n / nLife := by
  have hInc : 0 ≤ n / nLife := div_nonneg hn (le_of_lt hLife)
  unfold minerStep
  exact ⟨by linarith, hInc⟩

/-- **fatigue.miner_rupture_refused**:
    Any damage state `d ≥ 1` is classified as `MinerVerdict.ruptured`. -/
theorem miner_rupture_refused (d : ℚ) (hRup : 1 ≤ d) :
    minerVerdict d = MinerVerdict.ruptured := by
  unfold minerVerdict
  have hNot : ¬ (d < 1) := not_lt.mpr hRup
  simp [hNot]

/-- **fatigue.paris_growth_monotone**:
    Under the Paris law `da/dN = C * (ΔK)^m` with `C ≥ 0`, `ΔK ≥ 0`, `dN ≥ 0`,
    crack length is non-decreasing (`a ≤ parisStep a dN c deltaK m`) and the
    fracture dissipation increment `dN * C * (ΔK)^m` is non-negative (`SecondLaw`
    passive step). -/
theorem paris_growth_monotone (a dN c deltaK : ℚ) (m : ℕ)
    (hdN : 0 ≤ dN) (hC : 0 ≤ c) (hK : 0 ≤ deltaK) :
    a ≤ parisStep a dN c deltaK m ∧ 0 ≤ dN * c * deltaK ^ m := by
  have hPow : 0 ≤ deltaK ^ m := pow_nonneg hK m
  have hInc : 0 ≤ dN * c * deltaK ^ m := mul_nonneg (mul_nonneg hdN hC) hPow
  unfold parisStep
  exact ⟨by linarith, hInc⟩

end UMST.Fatigue
