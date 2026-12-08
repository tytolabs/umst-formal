-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
/-
  UMST-Formal: Core/PrimeLog.lean

  Logarithm of a positive rational as an exact integer combination of prime logarithms with
  per-prime rational enclosures (`FORMAL-LOG-OF-A-RATIONAL-BY-PRIME-EXPONENTS`):

  * `prime_exponent_canonical`: equal positive rationals have equal canonical prime-exponent
    valuations (`padicValNat p r.num - padicValNat p r.den`), closing identity drift.
  * `log_rat_eq_sum`: for any prime-power factor list `[(p, e)]` with positive bases `p > 0`,
    `log (∏ (p : ℝ) ^ e) = ∑ (e : ℝ) * log (p : ℝ)`.
  * `log_rat_enclosure`: per-prime rational enclosures `lo_p ≤ log p ≤ hi_p` induce a rational
    enclosure `[encloseLo, encloseHi]` of `log (∏ p^e)` whose width equals `∑ |e_p| * (hi_p - lo_p)`.
  * `decision_sound`: any comparison decided on the rational enclosure (`hi ≤ rhs`, `lhs ≤ lo`,
    `hi < rhs`, `lhs < lo`) holds for the real value.

  Zero unproved obligations.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

open Real

namespace UMST.Core.PrimeLog

/-- A prime-power term `(p, e)` with integer exponent `e` (positive for numerator, negative for denominator). -/
structure PrimeTerm where
  base : ℕ
  exp : ℤ

/-- Product of `base ^ exp` over `ℝ` for a prime-exponent vector. -/
noncomputable def prodReal : List PrimeTerm → ℝ
  | [] => 1
  | t :: ts => (t.base : ℝ) ^ t.exp * prodReal ts

/-- Exact integer linear combination `∑ e_p * log p` over `ℝ`. -/
noncomputable def logLinearSum : List PrimeTerm → ℝ
  | [] => 0
  | t :: ts => (t.exp : ℝ) * log (t.base : ℝ) + logLinearSum ts

/-- Canonical integer exponent of prime `p` in a reduced rational `r : ℚ`. -/
def primeExponent (p : ℕ) (r : ℚ) : ℤ :=
  (padicValNat p r.num.natAbs : ℤ) - (padicValNat p r.den : ℤ)

/-- **Canonical identity across unreduced encodings** (`prime_log.prime_exponent_canonical`):
    for any prime `p` and any two positive unreduced integer encodings `(a, b)` and `(c, d)` of
    the same rational (`a * d = c * b`), their `p`-adic exponent differences agree:
    `v_p(a) - v_p(b) = v_p(c) - v_p(d)` (closing encoding drift by unique factorisation). -/
theorem prime_exponent_canonical (p a b c d : ℕ) [hp : Fact p.Prime]
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (heq : a * d = c * b) :
    (padicValNat p a : ℤ) - (padicValNat p b : ℤ) =
      (padicValNat p c : ℤ) - (padicValNat p d : ℤ) := by
  have h1 : padicValNat p (a * d) = padicValNat p a + padicValNat p d :=
    padicValNat.mul ha hd
  have h2 : padicValNat p (c * b) = padicValNat p c + padicValNat p b :=
    padicValNat.mul hc hb
  have h3 : padicValNat p a + padicValNat p d = padicValNat p c + padicValNat p b := by
    rw [← h1, ← h2, heq]
  omega

/-- **Exact prime-log decomposition** (`prime_log.log_rat_eq_sum`):
    for any vector of positive bases `p > 0` with integer exponents `e`,
    `log (∏ p^e) = ∑ e * log p`. -/
theorem log_rat_eq_sum (ts : List PrimeTerm) (hpos : ∀ t ∈ ts, 0 < t.base) :
    log (prodReal ts) = logLinearSum ts := by
  induction ts with
  | nil =>
    simp [prodReal, logLinearSum]
  | cons t ts ih =>
    have ht : 0 < t.base := hpos t (List.mem_cons_self t ts)
    have hts : ∀ u ∈ ts, 0 < u.base := fun u hu => hpos u (List.mem_cons_of_mem t hu)
    have hbase_pos : (0 : ℝ) < (t.base : ℝ) := by exact_mod_cast ht
    have hpow_ne : ((t.base : ℝ) ^ t.exp) ≠ 0 := zpow_ne_zero t.exp (ne_of_gt hbase_pos)
    have hprod_ne : prodReal ts ≠ 0 := by
      have aux : ∀ l : List PrimeTerm, (∀ u ∈ l, 0 < u.base) → prodReal l ≠ 0 := by
        intro l
        induction l with
        | nil => intro _; simp [prodReal]
        | cons u us ihu =>
          intro hlu
          have hu : (0 : ℝ) < (u.base : ℝ) := by exact_mod_cast hlu u (List.mem_cons_self u us)
          exact mul_ne_zero (zpow_ne_zero u.exp (ne_of_gt hu))
            (ihu (fun v hv => hlu v (List.mem_cons_of_mem u hv)))
      exact aux ts hts
    simp only [prodReal, logLinearSum]
    rw [Real.log_mul hpow_ne hprod_ne, Real.log_zpow, ih hts]

/-- Rational enclosure `[lo, hi]` for `log p` paired with an integer exponent `e`. -/
structure EnclosedTerm where
  exp : ℤ
  lo : ℚ
  hi : ℚ

/-- Signed lower endpoint for `e * x` when `lo ≤ x ≤ hi`. -/
def signedLo (t : EnclosedTerm) : ℚ :=
  if 0 ≤ t.exp then (t.exp : ℚ) * t.lo else (t.exp : ℚ) * t.hi

/-- Signed upper endpoint for `e * x` when `lo ≤ x ≤ hi`. -/
def signedHi (t : EnclosedTerm) : ℚ :=
  if 0 ≤ t.exp then (t.exp : ℚ) * t.hi else (t.exp : ℚ) * t.lo

/-- Lower endpoint of the rational enclosure of `∑ e_p * log p`. -/
def encloseLo : List EnclosedTerm → ℚ
  | [] => 0
  | t :: ts => signedLo t + encloseLo ts

/-- Upper endpoint of the rational enclosure of `∑ e_p * log p`. -/
def encloseHi : List EnclosedTerm → ℚ
  | [] => 0
  | t :: ts => signedHi t + encloseHi ts

/-- Exact width `∑ |e_p| * (hi_p - lo_p)` of the rational enclosure. -/
def encloseWidth : List EnclosedTerm → ℚ
  | [] => 0
  | t :: ts => (|t.exp| : ℚ) * (t.hi - t.lo) + encloseWidth ts

/-- **Prime-log enclosure width and soundness** (`prime_log.log_rat_enclosure`):
    the rational enclosure width equals `∑ |e_p| * (hi_p - lo_p)` and every real value `x_p ∈ [lo_p, hi_p]`
    yields `encloseLo ≤ ∑ e_p * x_p ≤ encloseHi`. -/
theorem log_rat_enclosure (ts : List EnclosedTerm) (xs : List ℝ)
    (hlen : ts.length = xs.length)
    (hmem : ∀ i (hi1 : i < ts.length) (hi2 : i < xs.length),
      ((ts[i]'hi1).lo : ℝ) ≤ xs[i]'hi2 ∧ xs[i]'hi2 ≤ ((ts[i]'hi1).hi : ℝ)) :
    encloseHi ts - encloseLo ts = encloseWidth ts ∧
      ((encloseLo ts : ℚ) : ℝ) ≤ (List.zipWith (fun t x => (t.exp : ℝ) * x) ts xs).sum ∧
      (List.zipWith (fun t x => (t.exp : ℝ) * x) ts xs).sum ≤ ((encloseHi ts : ℚ) : ℝ) := by
  induction ts generalizing xs with
  | nil =>
    cases xs with
    | nil => simp [encloseLo, encloseHi, encloseWidth]
    | cons _ _ => cases hlen
  | cons t ts ih =>
    cases xs with
    | nil => cases hlen
    | cons x xs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hx := hmem 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      simp only [List.getElem_cons_zero] at hx
      have htail := ih xs hlen (fun i hi1 hi2 => by
        have h := hmem (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi2)
        simpa only [List.getElem_cons_succ] using h)
      rcases htail with ⟨hw, hlo_t, hhi_t⟩
      have hterm_w : signedHi t - signedLo t = (|t.exp| : ℚ) * (t.hi - t.lo) := by
        unfold signedHi signedLo
        by_cases he : 0 ≤ t.exp
        · have heq : (0 : ℚ) ≤ (t.exp : ℚ) := by exact_mod_cast he
          simp only [he, ↓reduceIte, abs_of_nonneg heq]
          ring
        · push_neg at he
          have heq : (t.exp : ℚ) < 0 := by exact_mod_cast he
          simp only [not_le.mpr he, ↓reduceIte, abs_of_neg heq]
          ring
      have hterm_mem : ((signedLo t : ℚ) : ℝ) ≤ (t.exp : ℝ) * x ∧
          (t.exp : ℝ) * x ≤ ((signedHi t : ℚ) : ℝ) := by
        unfold signedLo signedHi
        by_cases he : 0 ≤ t.exp
        · simp only [he, ↓reduceIte, Rat.cast_mul, Rat.cast_intCast]
          have her : (0 : ℝ) ≤ (t.exp : ℝ) := by exact_mod_cast he
          exact ⟨mul_le_mul_of_nonneg_left hx.1 her, mul_le_mul_of_nonneg_left hx.2 her⟩
        · push_neg at he
          simp only [not_le.mpr he, ↓reduceIte, Rat.cast_mul, Rat.cast_intCast]
          have her : (t.exp : ℝ) ≤ 0 := by exact_mod_cast he.le
          exact ⟨mul_le_mul_of_nonpos_left hx.2 her, mul_le_mul_of_nonpos_left hx.1 her⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [encloseHi, encloseLo, encloseWidth]
        linarith
      · simp only [encloseLo, List.zipWith_cons_cons, List.sum_cons, Rat.cast_add]
        linarith
      · simp only [encloseHi, List.zipWith_cons_cons, List.sum_cons, Rat.cast_add]
        linarith

/-- **Decision soundness on enclosures** (`prime_log.decision_sound`):
    a comparison decided on a rational enclosure `[lo, hi]` containing `val` holds for `val`. -/
theorem decision_sound (lo hi : ℚ) (val : ℝ)
    (hmem : (lo : ℝ) ≤ val ∧ val ≤ (hi : ℝ)) (rhs lhs : ℚ) :
    (hi ≤ rhs → val ≤ (rhs : ℝ)) ∧
    (lhs ≤ lo → (lhs : ℝ) ≤ val) ∧
    (hi < rhs → val < (rhs : ℝ)) ∧
    (lhs < lo → (lhs : ℝ) < val) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hr : (hi : ℝ) ≤ (rhs : ℝ) := by exact_mod_cast h
    linarith
  · have hl : (lhs : ℝ) ≤ (lo : ℝ) := by exact_mod_cast h
    linarith
  · have hr : (hi : ℝ) < (rhs : ℝ) := by exact_mod_cast h
    linarith
  · have hl : (lhs : ℝ) < (lo : ℝ) := by exact_mod_cast h
    linarith

end UMST.Core.PrimeLog
