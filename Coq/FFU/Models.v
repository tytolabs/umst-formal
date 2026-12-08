(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ======================================================================== *)
(*  UMSTFormal.FFU.Models — Unit and foundation-model relations (FFU-L1).   *)
(*                                                                          *)
(*  Twin of Lean/FFU/Models.lean, Agda/FFU/Models.agda,                     *)
(*  Haskell/UMST/FFU/Models.hs. Zero unproved obligations.                  *)
(* ======================================================================== *)

From Stdlib Require Import List QArith.
Import ListNotations.
Require Import UMSTFormal.Concrete.Gate UMSTFormal.Excitement UMSTFormal.Origin UMSTFormal.FFU.Unit.

(** ffu.ffu_offline_complete: a unit with an empty priors registry still descends on selection. *)
Theorem ffu_offline_complete (jointFreeEnergy : ThermodynamicState -> Q)
    (u : FrugalUnit ThermodynamicState)
    (cands : list (Cand (unit_state ThermodynamicState u)))
    (c : Cand (unit_state ThermodynamicState u)) :
  ctx_priors ThermodynamicState (unit_ctx ThermodynamicState u) = [] ->
  select jointFreeEnergy (unit_state ThermodynamicState u) cands = inl c ->
  (candEnergy jointFreeEnergy (unit_state ThermodynamicState u) c <
   jointFreeEnergy (unit_state ThermodynamicState u))%Q.
Proof.
  intros _ hsel.
  exact (unit_step_descends jointFreeEnergy u cands c hsel).
Qed.

(** ffu.fm_selected_no_worse: selection over fm ++ phys ++ base is no worse than any tagged member. *)
Theorem fm_selected_no_worse (jointFreeEnergy : ThermodynamicState -> Q)
    (src : ThermodynamicState)
    (fmCands physCands baseCands : list (Cand src))
    (c : Cand src) :
  select jointFreeEnergy src (fmCands ++ physCands ++ baseCands) = inl c ->
  forall c', In c' (fmCands ++ physCands ++ baseCands) ->
    evidenceTagged src c' = true ->
    (candEnergy jointFreeEnergy src c <= candEnergy jointFreeEnergy src c')%Q.
Proof.
  intros hsel.
  exact (proj2 (proj2 (select_minimal jointFreeEnergy src (fmCands ++ physCands ++ baseCands) c hsel))).
Qed.

(** ffu.fm_evidence_return: an admissible unit consuming sp_forecast returns non-empty evidence. *)
Theorem fm_evidence_return {S : Type} (u : FrugalUnit S) :
  In sp_forecast (unit_consumed S u) ->
  admissible_unit u ->
  unit_return S u sp_forecast <> [].
Proof.
  intros hin hadm.
  exact (hadm sp_forecast hin).
Qed.
