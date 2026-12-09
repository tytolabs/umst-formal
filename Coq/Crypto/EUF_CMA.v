(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* UMST — Coq twin of Lean/Crypto/EUF_CMA.lean (FORMAL-CRYPTO-NO-VACUOUS-STATEMENT; DRAFT on wip/pq-fable).
   A scheme carries its verify and its EUF-CMA assumption as a typed hypothesis; it does not contain an adversary. *)
Require Import UMSTFormal.Crypto.CryptoHypothesis.

Record Scheme := mkScheme {
  Signature : Type;
  Message : Type;
  PublicKey : Type;
  verify : PublicKey -> Message -> Signature -> bool;
  hypothesis : Record_;
  hyp : HypothesisRecord
}.

(* crypto.euf_cma.from_hypothesis *)
Definition MLDSAUnforgeability (S : Scheme) : HypothesisRecord := hyp S.
