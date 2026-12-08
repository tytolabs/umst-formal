-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
/-
  UMST-Formal: Origin.lean

  Origin / paid-prediction constitution (ORIGIN-L0).
  Four orthogonal judgments:
    1. Genesis / Origin: registered `senseNow`, `simulate` (from `Grounded` start), or `prior`.
    2. Accurate: `f.hat = env (f.t + f.τ)`.
    3. Admissible: `CoreAdmissible K S old new`.
    4. Honest spend / dignity: `UMST.Formal.Dignity.honest_spend` on the device rail only.

  Rules enforced:
    - `licensedToDispatch` requires `HasRegisteredOrigin ∧ CoreAdmissible`.
    - An empty `EnvContext` has an empty `Origin` type (`origin_empty_of_empty_ctx`).
    - A `Lucky` forecast (accurate, zero device spend, no registered origin) is never
      licensed to dispatch (`lucky_not_licensed`) and cannot raise dignity on the device rail
      (`lucky_cannot_raise_dignity`, `lucky_dignity_step_unchanged`).
    - No fourth constructor for self-reflection: self-reflection is `senseNow` on an internal
      registered receipt channel.

  Zero unproved obligations; imports only acting-fibre modules (`Core.Gate`, `DualLedger`, `Dignity`).
-/

import DualLedger
import Dignity
import Core.Gate

namespace UMST

/-- A registered sensor reader producing a state on demand (flattened v1; sigma carrier optional). -/
structure ReadReg (S : Type) where
  id   : String
  read : Unit → S

/-- A registered physical evolution field advancing a state over horizon `τ : ℚ`. -/
structure FieldReg (S : Type) where
  id   : String
  step : S → ℚ → S

/-- A registered prior density with declared entropy and typicality slack. -/
structure RegisteredPrior (S : Type) where
  id      : String
  pdf     : S → ℚ
  entropy : ℚ
  slack   : ℚ

/-- The environment registry context of readers, fields, and priors. -/
structure EnvContext (S : Type) where
  reads  : List (ReadReg S)
  fields : List (FieldReg S)
  priors : List (RegisteredPrior S)

/-- Look up a registered reader by identifier. -/
def lookupRead {S : Type} (ctx : EnvContext S) (rid : String) : Option (ReadReg S) :=
  ctx.reads.find? (fun r => r.id == rid)

/-- Look up a registered evolution field by identifier. -/
def lookupField {S : Type} (ctx : EnvContext S) (mid : String) : Option (FieldReg S) :=
  ctx.fields.find? (fun f => f.id == mid)

/-- Look up a registered prior by identifier. -/
def lookupPrior {S : Type} (ctx : EnvContext S) (pid : String) : Option (RegisteredPrior S) :=
  ctx.priors.find? (fun p => p.id == pid)

theorem lookupRead_empty {S : Type} (ctx : EnvContext S) (rid : String)
    (hr : ctx.reads = []) : lookupRead ctx rid = none := by
  simp [lookupRead, hr]

theorem lookupField_empty {S : Type} (ctx : EnvContext S) (mid : String)
    (hf : ctx.fields = []) : lookupField ctx mid = none := by
  simp [lookupField, hf]

theorem lookupPrior_empty {S : Type} (ctx : EnvContext S) (pid : String)
    (hp : ctx.priors = []) : lookupPrior ctx pid = none := by
  simp [lookupPrior, hp]

/-- Two-rail forecast invoice: evaluating device (`compute_j`) vs gated body (`material_j`). -/
structure ForecastInvoice where
  device : ℚ
  body   : ℚ
  deriving Repr

/-- Convert a forecast invoice into the dual energy ledger. -/
def ForecastInvoice.toDualLedger (inv : ForecastInvoice) : UMST.DualLedger :=
  ⟨inv.device, inv.body⟩

/-- A forecast of state `hat` at time `t + τ` carrying its two-rail invoice. -/
structure Forecast (S : Type) where
  t       : ℚ
  τ       : ℚ
  hat     : S
  invoice : ForecastInvoice

/-- Grounded initial state for `simulate`: must itself originate from a registered reader or prior. -/
inductive Grounded (S : Type) (ctx : EnvContext S) : S → Type where
  | fromSense (rid : String) (r : ReadReg S)
      (hLookup : lookupRead ctx rid = some r) :
      Grounded S ctx (r.read ())
  | fromPrior (pid : String) (p : RegisteredPrior S) (seed : S)
      (hLookup : lookupPrior ctx pid = some p)
      (hPdfPos : 0 < p.pdf seed) :
      Grounded S ctx seed

/-- Registered genesis of a forecast: exactly three constructors (`senseNow`, `simulate`, `prior`). -/
inductive Origin (S : Type) (ctx : EnvContext S) (f : Forecast S) : Type where
  | senseNow (rid : String) (r : ReadReg S)
      (hLookup : lookupRead ctx rid = some r)
      (hτ : f.τ = 0)
      (hHat : f.hat = r.read ()) :
      Origin S ctx f
  | simulate (mid : String) (fld : FieldReg S) (s0 : S)
      (hGrounded : Grounded S ctx s0)
      (hLookup : lookupField ctx mid = some fld)
      (hHat : f.hat = fld.step s0 f.τ) :
      Origin S ctx f
  | prior (pid : String) (p : RegisteredPrior S)
      (hLookup : lookupPrior ctx pid = some p)
      (hPdfPos : 0 < p.pdf f.hat) :
      Origin S ctx f

/-- Judgment 1: the forecast has a registered origin in `ctx`. -/
def HasRegisteredOrigin (S : Type) (ctx : EnvContext S) (f : Forecast S) : Prop :=
  Nonempty (Origin S ctx f)

/-- Judgment 2: post-hoc accuracy against the environment trajectory (orthogonal to Origin). -/
def Accurate (S : Type) (env : ℚ → S) (f : Forecast S) : Prop :=
  f.hat = env (f.t + f.τ)

/-- Dispatch licence: requires both a registered origin and an admissible body transition. -/
def licensedToDispatch (K : Type) [LinearOrderedField K] [UMST.Core.ThermodynamicScalar K]
    (S : Type) [UMST.Core.ThermodynamicSystem K S]
    (ctx : EnvContext S) (f : Forecast S) (old new : S) : Prop :=
  HasRegisteredOrigin S ctx f ∧ UMST.Core.CoreAdmissible K S old new

/-- A lucky hit: accurate, zero device spend, and no registered origin. -/
def Lucky (S : Type) (ctx : EnvContext S) (env : ℚ → S) (f : Forecast S) : Prop :=
  Accurate S env f ∧ f.invoice.device = 0 ∧ ¬ HasRegisteredOrigin S ctx f

/-- An empty context admits no registered origin. -/
theorem origin_empty_of_empty_ctx {S : Type} (ctx : EnvContext S) (f : Forecast S)
    (h_empty : ctx.reads = [] ∧ ctx.fields = [] ∧ ctx.priors = []) :
    IsEmpty (Origin S ctx f) := by
  constructor
  intro orig
  cases orig with
  | senseNow rid r hLookup _ _ =>
      rw [lookupRead_empty ctx rid h_empty.1] at hLookup
      cases hLookup
  | simulate mid fld s0 _ hLookup _ =>
      rw [lookupField_empty ctx mid h_empty.2.1] at hLookup
      cases hLookup
  | prior pid p hLookup _ =>
      rw [lookupPrior_empty ctx pid h_empty.2.2] at hLookup
      cases hLookup

/-- Equivalent negated-proposition form of `origin_empty_of_empty_ctx`. -/
theorem not_hasRegisteredOrigin_of_empty_ctx {S : Type} (ctx : EnvContext S) (f : Forecast S)
    (h_empty : ctx.reads = [] ∧ ctx.fields = [] ∧ ctx.priors = []) :
    ¬ HasRegisteredOrigin S ctx f := by
  intro ⟨orig⟩
  exact (origin_empty_of_empty_ctx ctx f h_empty).false orig

/-- A lucky forecast is never licensed to dispatch matter. -/
theorem lucky_not_licensed {K : Type} [LinearOrderedField K] [UMST.Core.ThermodynamicScalar K]
    {S : Type} [UMST.Core.ThermodynamicSystem K S]
    (ctx : EnvContext S) (env : ℚ → S) (f : Forecast S) (old new : S)
    (hLucky : Lucky S ctx env f) :
    ¬ licensedToDispatch K S ctx f old new := by
  intro hLic
  exact hLucky.2.2 hLic.1

/-- Rational arithmetic form: zero device spend cannot cover a positive Landauer cost. -/
theorem lucky_cannot_raise_dignity
    (device_j delta_mi_bits kT_ln2 : ℚ)
    (h_device : device_j = 0)
    (h_kT : 0 < kT_ln2)
    (h_bits : 0 < delta_mi_bits) :
    ¬ (kT_ln2 * delta_mi_bits ≤ device_j) := by
  rw [h_device]
  intro h_honest
  have h_pos : 0 < kT_ln2 * delta_mi_bits := mul_pos h_kT h_bits
  linarith

/-- Bridge to `UMST.Formal.Dignity`: a `Lucky` forecast with positive claimed MI bits fails
    `honest_spend` and leaves `dignity_step` unchanged on the device rail. -/
theorem lucky_dignity_step_unchanged
    {S : Type} (ctx : EnvContext S) (env : ℚ → S) (f : Forecast S)
    (T : ℝ) (hT : 0 < T) (d : UMST.Formal.Dignity.Dignity)
    (c : UMST.Formal.Dignity.DignityClaim)
    (hLucky : Lucky S ctx env f)
    (hDeviceBind : c.delta_energy_j = (f.invoice.device : ℝ))
    (hBitsPos : 0 < c.delta_mi_bits) :
    (UMST.Formal.Dignity.dignity_step T hT d c).value = d.value := by
  have hNotHonest : ¬ UMST.Formal.Dignity.honest_spend T c := by
    unfold UMST.Formal.Dignity.honest_spend
    rw [hDeviceBind, hLucky.2.1]
    simp only [Rat.cast_zero]
    have hkT : 0 < UMST.Formal.Dignity.landauer_joules_per_bit T :=
      UMST.Formal.Dignity.landauer_joules_per_bit_pos hT
    have hPos : 0 < UMST.Formal.Dignity.landauer_joules_per_bit T * c.delta_mi_bits :=
      mul_pos hkT hBitsPos
    linarith
  exact UMST.Formal.Dignity.dignity_flags_sub_landauer_claims hT d c hNotHonest

/-- Nonnegative device and body rails in a `ForecastInvoice` give a nonnegative `DualLedger` total. -/
theorem origin_invoice_dualLedger_nonneg (inv : ForecastInvoice)
    (hd : 0 ≤ inv.device) (hb : 0 ≤ inv.body) :
    0 ≤ inv.toDualLedger.total :=
  UMST.dualLedger_total_nonneg inv.toDualLedger hd hb

end UMST
