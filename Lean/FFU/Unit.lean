-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
/-
  UMST-Formal: FFU/Unit.lean

  Frugal Foundation Unit core laws (FFU-L1-UNIT-LEAN), composed from
  `ExcitementProofs`, `Origin`, `Core.Gate`, `DualLedger`, and `Dignity`.

  Theorems:
    - `unit_step_descends`: any step selected by `Excitement.select` strictly lowers
      the unit's global free energy (`jointFreeEnergy c.tgt + c.ledger.total < jointFreeEnergy src`).
    - `unit_step_admissible`: the selected step satisfies `Admissible src c.tgt`.
    - `unit_dispatch_licensed`: a body transition of the unit requires `HasRegisteredOrigin ∧ CoreAdmissible`.
    - `unit_lucky_no_dignity`: a `Lucky` forecast with positive claimed MI leaves `dignity_step` unchanged.
    - `empty_return_inadmissible`: a unit with an empty evidence return for any consumed spine is inadmissible.

  Zero unproved obligations.
-/

import Excitement
import ExcitementProofs
import Origin
import Dignity
import Core.Gate

namespace UMST.FFU

open UMST.Core
open UMST.Excitement

/-- Identifiers for infrastructure spines a Frugal Foundation Unit may consume. -/
inductive SpineId where
  | formal
  | ucrs
  | urge
  | arcs
  | web
  | semantics
  | chem
  | runtime
  | hal
  | meta
  | selector
  | forecast
  deriving DecidableEq, Repr

/-- Evidence record returned by a unit to a consumed spine. -/
structure EvidenceRecord where
  spine  : SpineId
  digest : Nat
  deriving DecidableEq, Repr

/-- Minimal unit carrier for admissibility and evidence-return accounting. -/
structure FrugalUnit (S : Type) where
  state          : S
  ctx            : UMST.EnvContext S
  consumed       : List SpineId
  evidenceReturn : SpineId → List EvidenceRecord

/-- Bidirectional evidence return admissibility: every consumed spine receives non-empty evidence. -/
def admissibleUnit {S : Type} (u : FrugalUnit S) : Prop :=
  ∀ s ∈ u.consumed, u.evidenceReturn s ≠ []

/-- **ffu.unit_step_descends**: a selected unit transition strictly lowers global free energy
    after paying both rails of the dual ledger. -/
theorem unit_step_descends {S : Type} [ThermodynamicSystem ℚ S] [AdmissibleSystem ℚ S]
    [JointThermo ℚ S] (u : FrugalUnit S)
    (cands : List (Cand (K := ℚ) u.state)) (c : Cand (K := ℚ) u.state)
    (hsel : Excitement.select u.state cands = Sum.inl c) :
    jointFreeEnergy c.tgt + DualLedger.total c.ledger < jointFreeEnergy u.state :=
  Excitement.select_descent u.state cands c hsel

/-- **ffu.unit_step_admissible**: a selected unit transition is admissible. -/
theorem unit_step_admissible {S : Type} [ThermodynamicSystem ℚ S] [AdmissibleSystem ℚ S]
    [JointThermo ℚ S] (u : FrugalUnit S)
    (cands : List (Cand (K := ℚ) u.state)) (c : Cand (K := ℚ) u.state)
    (hsel : Excitement.select u.state cands = Sum.inl c) :
    Admissible u.state c.tgt :=
  (Excitement.select_admissible_from_result u.state cands c hsel).1

/-- **ffu.unit_dispatch_licensed**: a body transition of the unit is licensed only when
    the forecast has a registered origin in `u.ctx` and the body transition is `CoreAdmissible`. -/
theorem unit_dispatch_licensed {K : Type} [LinearOrderedField K] [ThermodynamicScalar K]
    {S : Type} [ThermodynamicSystem K S]
    (u : FrugalUnit S) (f : UMST.Forecast S) (new : S)
    (hLic : UMST.licensedToDispatch K S u.ctx f u.state new) :
    UMST.HasRegisteredOrigin S u.ctx f ∧ CoreAdmissible K S u.state new :=
  hLic

/-- **ffu.unit_lucky_no_dignity**: a `Lucky` forecast with zero device spend and positive
    claimed mutual information leaves `Dignity.dignity_step` unchanged. -/
theorem unit_lucky_no_dignity {S : Type} (u : FrugalUnit S) (env : ℚ → S) (f : UMST.Forecast S)
    (T : ℝ) (hT : 0 < T) (d : UMST.Formal.Dignity.Dignity)
    (c : UMST.Formal.Dignity.DignityClaim)
    (hLucky : UMST.Lucky S u.ctx env f)
    (hDeviceBind : c.delta_energy_j = (f.invoice.device : ℝ))
    (hBitsPos : 0 < c.delta_mi_bits) :
    (UMST.Formal.Dignity.dignity_step T hT d c).value = d.value :=
  UMST.lucky_dignity_step_unchanged u.ctx env f T hT d c hLucky hDeviceBind hBitsPos

/-- **ffu.empty_return_inadmissible**: a unit with an empty evidence return for any
    consumed spine is inadmissible. -/
theorem empty_return_inadmissible {S : Type} (u : FrugalUnit S)
    (hEmpty : ∃ s ∈ u.consumed, u.evidenceReturn s = []) :
    ¬ admissibleUnit u := by
  intro hAdm
  obtain ⟨s, hsMem, hsNil⟩ := hEmpty
  exact hAdm s hsMem hsNil

end UMST.FFU
