-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: MIT
/-
  UMST — crypto hypothesis metadata (NOT `PhysicsAxiom`).

  Physics stack: the one predicate `SecondLaw` (erase-instance anchor `LandauerLaw.physicalSecondLaw`), a hypothesis; no axiom.
  Crypto warrant: private app §14bis.f-S-0 Measurement witnesses (umst-algebra `s0_crypto_*` tests).
  Bridge rows: Tier-2 compose targets (e.g. L-S3 amplitude bound) — not Landauer.
-/

namespace UMST
namespace CryptoHypothesis

/-- Hypothesis record: every crypto-layer assumption carries provenance text. -/
structure Record where
  provenance : String
  deriving Inhabited

/-- Tier-2 bridge between proved quantum lemmas and meso observables (not second law). -/
structure BridgeRecord extends Record

/-- The security games a computational hypothesis quantifies over (FORMAL-CRYPTO-NO-VACUOUS-STATEMENT). -/
inductive Game where
  | collisionResistance
  | eufCma
  | sufCma
  | indCca2
  deriving DecidableEq, Repr

/-- A typed absence: the value is not supplied here, and `followUp` names the filed cell that supplies it. -/
structure Absent where
  followUp : String
  deriving Repr

/-- What kind of assumption a hypothesis is. -/
inductive Kind where
  /-- An adversary-class bound in a named game, resting on a named reduction (text cited at the source). -/
  | computational (game : Game) (reduction : String)
  /-- A fact taken from a named source (author, title, year, section). -/
  | cited (source : String)
  /-- A Tier-2 bridge between a proved lemma and an observable. -/
  | bridge

/-- **crypto.hypothesis.record**: an assumption with its kind and the semantics it still lacks. A hypothesis is a
value carried by a scheme, never a `theorem`, never a `True` field. -/
structure Hypothesis extends Record where
  kind : Kind
  /-- The game semantics (adversary class, win probability, bound ε) do not exist in umst-formal; this names the
  filed cell that supplies them (FORMAL-CRYPTO-GAME-SEMANTICS). -/
  semantics : Absent

end CryptoHypothesis
end UMST
