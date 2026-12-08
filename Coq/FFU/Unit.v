(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ======================================================================== *)
(*  UMSTFormal.FFU.Unit — Frugal Foundation Unit core laws (FFU-L1).        *)
(*                                                                          *)
(*  Twin of Lean/FFU/Unit.lean, Agda/FFU/Unit.agda, Haskell/UMST/FFU/Unit.hs*)
(*  Zero unproved obligations.                                              *)
(* ======================================================================== *)

From Stdlib Require Import List QArith Reals.
Import ListNotations.
Require Import UMSTFormal.Concrete.Gate UMSTFormal.Excitement UMSTFormal.Origin UMSTFormal.Dignity.

Inductive SpineId : Type :=
  | sp_formal | sp_ucrs | sp_urge | sp_arcs | sp_web | sp_semantics
  | sp_chem | sp_runtime | sp_hal | sp_meta | sp_selector | sp_forecast.

Record EvidenceRecord : Type := mkEvidenceRecord {
  ev_spine  : SpineId;
  ev_digest : nat
}.

Record FrugalUnit (S : Type) : Type := mkFrugalUnit {
  unit_state    : S;
  unit_ctx      : EnvContext S;
  unit_consumed : list SpineId;
  unit_return   : SpineId -> list EvidenceRecord
}.

Definition admissible_unit {S : Type} (u : FrugalUnit S) : Prop :=
  forall s, In s (unit_consumed S u) -> unit_return S u s <> [].

(** ffu.unit_step_descends: a selected unit step strictly lowers global free energy. *)
Theorem unit_step_descends (jointFreeEnergy : ThermodynamicState -> Q)
    (u : FrugalUnit ThermodynamicState)
    (cands : list (Cand (unit_state ThermodynamicState u)))
    (c : Cand (unit_state ThermodynamicState u)) :
  select jointFreeEnergy (unit_state ThermodynamicState u) cands = inl c ->
  (candEnergy jointFreeEnergy (unit_state ThermodynamicState u) c <
   jointFreeEnergy (unit_state ThermodynamicState u))%Q.
Proof.
  exact (select_descent jointFreeEnergy (unit_state ThermodynamicState u) cands c).
Qed.

(** ffu.unit_step_admissible: a selected unit transition is admissible. *)
Theorem unit_step_admissible (jointFreeEnergy : ThermodynamicState -> Q)
    (u : FrugalUnit ThermodynamicState)
    (cands : list (Cand (unit_state ThermodynamicState u)))
    (c : Cand (unit_state ThermodynamicState u)) :
  select jointFreeEnergy (unit_state ThermodynamicState u) cands = inl c ->
  admissible (unit_state ThermodynamicState u) (tgt (unit_state ThermodynamicState u) c).
Proof.
  intros _. exact (step (unit_state ThermodynamicState u) c).
Qed.

(** ffu.unit_dispatch_licensed: dispatch licence requires registered origin and CoreAdmissible. *)
Theorem unit_dispatch_licensed {S : Type} (u : FrugalUnit S) (f : Forecast S)
    (rho_old rho_new psi_old psi_new : Q) :
  licensed_to_dispatch S (unit_ctx S u) f rho_old rho_new psi_old psi_new ->
  HasRegisteredOrigin S (unit_ctx S u) f /\
  UMSTFormal.Core.Gate.core_admissible rho_old rho_new psi_old psi_new.
Proof.
  intros h. exact h.
Qed.

(** ffu.unit_lucky_no_dignity: zero device spend with positive claimed MI leaves dignity unchanged. *)
Theorem unit_lucky_no_dignity (T : R) (d : Dignity) (c : DignityClaim) :
  (0 < T)%R ->
  (delta_energy_j c = 0)%R ->
  (0 < delta_mi_bits c)%R ->
  dignity_step T d c = value d.
Proof.
  exact (lucky_dignity_step_unchanged T d c).
Qed.

(** ffu.empty_return_inadmissible: empty evidence return for any consumed spine is inadmissible. *)
Theorem empty_return_inadmissible {S : Type} (u : FrugalUnit S) :
  (exists s, In s (unit_consumed S u) /\ unit_return S u s = []) ->
  ~ admissible_unit u.
Proof.
  intros [s [hin hnil]] hadm.
  exact (hadm s hin hnil).
Qed.
