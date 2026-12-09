-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: MIT
/-
  UMST-Formal — L-S1 ML-DSA EUF-CMA (NIST FIPS 204).

  Layer: **CryptoHypothesis** (NOT `PhysicsAxiom`).
  Warrant: private app §14bis.f-S-0 Measurement — `s0_crypto_sig_kat`, `s0_crypto_sig_roundtrip`,
    `s0_crypto_sig_constant_time`, `s0_crypto_hash_kat`, `s0_crypto_malformed_input`
    (umst-algebra/tests).
  Physics stack: unchanged — the one predicate `SecondLaw`, a hypothesis (erase-instance anchor `LandauerLaw.physicalSecondLaw`).
  Full ROM proof: research-frontier residue `R-LS1-full`.

  **No axiom.** Unforgeability is the scheme's `hyp : Hypothesis` of kind `computational .eufCma`: a scheme
  does not contain its adversary, so the former field `forge` and its `forge pk qs = none ∨ True` (which held
  without content) are gone (FORMAL-CRYPTO-NO-VACUOUS-STATEMENT); the game semantics is a typed Absent naming
  FORMAL-CRYPTO-GAME-SEMANTICS. The composite of SEC-COMPOSITE-SIGNATURE is EUF-CMA and not SUF-CMA (RFC 10073 as
  the king read it, re-opened by the builder before citing).
-/

import Crypto.CryptoHypothesis

namespace Crypto
namespace EUF_CMA

def hypothesisMeta : UMST.CryptoHypothesis.Record :=
  { provenance :=
      "CryptoHypothesis/L-S1 ML-DSA-65 EUF-CMA ROM; NIST FIPS 204; " ++
      "warrant=s0_crypto_sig_kat,s0_crypto_sig_roundtrip,s0_crypto_sig_constant_time," ++
      "s0_crypto_hash_kat,s0_crypto_malformed_input; " ++
      "NOT LandauerLaw.physicalSecondLaw" }

/-- A signature scheme together with its unforgeability hypothesis and provenance. -/
structure Scheme where
  Signature : Type
  Message   : Type
  PublicKey : Type
  /-- Signature acceptance. -/
  verify    : PublicKey → Message → Signature → Bool
  /-- Provenance record; never `PhysicsAxiom`. -/
  hypothesis : UMST.CryptoHypothesis.Record
  /-- The EUF-CMA assumption, typed. -/
  hyp       : UMST.CryptoHypothesis.Hypothesis

/-- **crypto.euf_cma.from_hypothesis**: the unforgeability assumption of a scheme (a hypothesis value). -/
def MLDSAUnforgeability (S : Scheme) : UMST.CryptoHypothesis.Hypothesis := S.hyp

end EUF_CMA
end Crypto
