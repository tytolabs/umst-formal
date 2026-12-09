-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: MIT
/-
  UMST-Formal — L-S2 SHA-3 collision resistance (NIST FIPS 202).

  Collision resistance is computational: for a hash whose input set is larger than its output set, collisions
  exist (`collision_exists_of_card_lt`, a theorem with content), so the injective form `h i₁ = h i₂ → i₁ = i₂`
  is false for every real hash and is never stated. The assumption is the scheme's `hyp : Hypothesis` of kind
  `computational .collisionResistance`, whose game semantics is a typed Absent naming FORMAL-CRYPTO-GAME-SEMANTICS.
  (The former `SHA3Resistance : … → i₁ = i₂ ∨ True` held by `Or.inr trivial`; FORMAL-CRYPTO-NO-VACUOUS-STATEMENT.)
  Warrant: `s0_crypto_hash_kat` (cross-linked from L-S1 hypothesisMeta).

  **No axiom.** The carriers are fields of `Scheme`, so the abstraction is instantiable: a concrete
  hash supplies `Hash`, `Input` and `h` and the theorem applies to it. Physics stack unchanged —
  the sole physical law in the workspace is the predicate `LandauerLaw.physicalSecondLaw`.
-/

import Mathlib.Data.Fintype.Card
import Crypto.CryptoHypothesis

namespace Crypto
namespace Collision

/-- An opaque hash scheme. The carriers assert nothing; they exist so the theorem below
    quantifies over every hash function rather than one chosen representation. -/
structure Scheme where
  Hash  : Type
  Input : Type
  h     : Input → Hash
  /-- The collision-resistance assumption of this hash, as a typed hypothesis. -/
  hyp   : UMST.CryptoHypothesis.Hypothesis

/-- **crypto.collision.exists_of_card_lt**: a hash with fewer outputs than inputs has a collision (pigeonhole,
Mathlib `Fintype.exists_ne_map_eq_of_card_lt`). -/
theorem collision_exists_of_card_lt (S : Scheme) [Fintype S.Hash] [Fintype S.Input]
    (hcard : Fintype.card S.Hash < Fintype.card S.Input) :
    ∃ i₁ i₂ : S.Input, i₁ ≠ i₂ ∧ S.h i₁ = S.h i₂ :=
  Fintype.exists_ne_map_eq_of_card_lt S.h hcard

/-- **crypto.collision.from_hypothesis**: the collision-resistance assumption of a scheme (a hypothesis value, not
a theorem). -/
def SHA3Resistance (S : Scheme) : UMST.CryptoHypothesis.Hypothesis := S.hyp

end Collision
end Crypto
