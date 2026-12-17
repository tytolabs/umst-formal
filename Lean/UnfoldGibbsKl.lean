-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

import Mathlib.Tactic

/-!
  # UnfoldGibbsKl (`UNFOLD-GIBBS-KL-IDENTITY`)

  Gibbs–KL storage identity and relative entropy contraction (Laws L3, L8 and
  Statement C6):
  1. `gibbs_kl_identity`: for any state with internal energy `U`, entropy `H`,
     equilibrium free energy `F_eq`, and temperature factor `kBT > 0`, defining
     `F = U - kBT * H` and `KL = (F - F_eq) / kBT` satisfies
     `kBT * KL = F - F_eq` identically, and `KL ≥ 0 ↔ F_eq ≤ F`.
  2. `gibbs_channel_free_energy_descent` (Statement C6): if a Gibbs-preserving
     stochastic channel `K` (`π K = π`) contracts relative entropy
     `D(pK ‖ π) ≤ D(p ‖ π)`, then free energy is non-increasing: `F[pK] ≤ F[p]`.
  3. `non_gibbs_channel_raises_free_energy_refused`: a planted non-Gibbs-preserving
     channel that raises free energy (`F[pK] > F[p]`) violates the Gibbs-contraction
     predicate and is refused.
-/

namespace UMST.UnfoldGibbsKl

/-- Helmholtz free energy `F = U - kBT * H`. -/
def freeEnergy (kBT u h : ℚ) : ℚ :=
  u - kBT * h

/-- Gibbs–KL identity: `kBT * kl = F - F_eq` when `kl = (F - F_eq) / kBT` (`kBT > 0`). -/
theorem gibbs_kl_identity (kBT f fEq : ℚ) (hkBT : 0 < kBT) :
    kBT * ((f - fEq) / kBT) = f - fEq := by
  have hne : kBT ≠ 0 := ne_of_gt hkBT
  field_simp [hne]

/-- **gibbs_kl.nonneg_iff_free_energy_ge**:
    Relative entropy `(F - F_eq) / kBT` is non-negative iff `F_eq ≤ F` (relative
    entropy as Lyapunov storage function). -/
theorem gibbs_kl_nonneg_iff (kBT f fEq : ℚ) (hkBT : 0 < kBT) :
    0 ≤ (f - fEq) / kBT ↔ fEq ≤ f := by
  rw [le_div_iff₀ hkBT, zero_mul]
  constructor <;> intro h <;> linarith

/-- **gibbs_kl.channel_free_energy_descent** (Statement C6):
    For any Gibbs-preserving channel (`π K = π`) satisfying relative-entropy
    contraction `klAfter ≤ klBefore` with `kBT * kl = F - F_eq`, free energy is
    non-increasing: `fAfter ≤ fBefore`. -/
theorem gibbs_channel_free_energy_descent (kBT fEq fBefore fAfter klBefore klAfter : ℚ)
    (hkBT : 0 < kBT)
    (hBefore : kBT * klBefore = fBefore - fEq)
    (hAfter : kBT * klAfter = fAfter - fEq)
    (hDPI : klAfter ≤ klBefore) :
    fAfter ≤ fBefore := by
  have hMul : kBT * klAfter ≤ kBT * klBefore :=
    mul_le_mul_of_nonneg_left hDPI (le_of_lt hkBT)
  linarith

/-- **gibbs_kl.non_gibbs_channel_refused**:
    A planted channel raising free energy (`fBefore < fAfter`) cannot satisfy
    relative-entropy contraction `klAfter ≤ klBefore` under the Gibbs–KL identity. -/
theorem non_gibbs_channel_refused (kBT fEq fBefore fAfter klBefore klAfter : ℚ)
    (hkBT : 0 < kBT)
    (hBefore : kBT * klBefore = fBefore - fEq)
    (hAfter : kBT * klAfter = fAfter - fEq)
    (hRaise : fBefore < fAfter) :
    ¬ (klAfter ≤ klBefore) := by
  intro hDPI
  have hDesc := gibbs_channel_free_energy_descent kBT fEq fBefore fAfter klBefore klAfter
    hkBT hBefore hAfter hDPI
  linarith

/-- **gibbs_kl.equilibrium_zero_kl**:
    At equilibrium (`F = F_eq`), relative entropy vanishes identically. -/
theorem equilibrium_zero_kl (kBT fEq : ℚ) :
    (fEq - fEq) / kBT = 0 := by
  simp

end UMST.UnfoldGibbsKl
