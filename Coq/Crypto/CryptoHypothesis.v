(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* UMST — Coq twin of Lean/Crypto/CryptoHypothesis.lean (FORMAL-CRYPTO-NO-VACUOUS-STATEMENT; DRAFT on wip/pq-fable).
   crypto.hypothesis.record: an assumption is a value with a kind and a typed Absent for its game semantics. *)
From Stdlib Require Import String.

Record Record_ := mkRecord { provenance : string }.

Inductive Game := CollisionResistance | EufCma | SufCma | IndCca2.

Record Absent := mkAbsent { followUp : string }.

Inductive Kind :=
  | Computational (g : Game) (reduction : string)
  | Cited (source : string)
  | Bridge.

(* crypto.hypothesis.record *)
Record HypothesisRecord := mkHypothesis {
  hyp_record : Record_;
  kind : Kind;
  semantics : Absent
}.
