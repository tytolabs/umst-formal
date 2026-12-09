-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: MIT
/-
  UMST-Formal — L-S3 side-channel upper bound.

  **Compose target:** `UMST.Quantum.quantumMutualInfo_le` lives in umst-formal-double-slit, which depends on
  umst-formal, so umst-formal cannot import it; the quantum statement is a typed Absent naming
  FORMAL-PQ-LEAKAGE-IN-BITS (the former 'Blocked: KroneckerEigen' note is stale: KroneckerEigen builds, census 5556).

  **BridgeHypothesis:** `amplitude_bound_le_one` (Tier-2; `R-LS3-bridge-prove`).

  Physics: the one predicate `SecondLaw` (erase-instance anchor `LandauerLaw.physicalSecondLaw`); crypto and bridge rows do not extend it.

  **No axiom.** The bound is a field of `Spec`, discharged where a channel model is supplied.
-/

import Mathlib.Data.Real.Basic
import Crypto.CryptoHypothesis

namespace Crypto
namespace SideChannel

def bridgeMeta : UMST.CryptoHypothesis.BridgeRecord :=
  { provenance :=
      "BridgeHypothesis/L-S3 amplitude≤1; compose target quantumMutualInfo_le; " ++
      "blocked=R-LS3-compose-kronecker; NOT LandauerLaw.physicalSecondLaw" }

/-- A side-channel model together with its amplitude bound and provenance. -/
structure Spec where
  Channel             : Type
  AttackerObservation : Channel → Type
  amplitude_bound     : ∀ c : Channel, AttackerObservation c → Real
  /-- Tier-2 bridge: observed side-channel amplitude is bounded by 1. -/
  amplitude_bound_le_one :
    ∀ (c : Channel) (obs : AttackerObservation c), amplitude_bound c obs ≤ 1
  /-- Provenance for the bridge hypothesis above; never `PhysicsAxiom`. -/
  bridge : UMST.CryptoHypothesis.BridgeRecord

/-- **crypto.side_channel.from_hypothesis**: the channel's observed amplitude is at most 1 (the bridge field; the
former `∨ True` disjunct is gone). -/
theorem UpperBound (S : Spec) (c : S.Channel) (obs : S.AttackerObservation c) :
    S.amplitude_bound c obs ≤ 1 :=
  S.amplitude_bound_le_one c obs

end SideChannel
end Crypto
