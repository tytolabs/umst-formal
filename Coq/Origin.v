(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ======================================================================== *)
(*  UMSTFormal.Origin — Origin / paid-prediction constitution (ORIGIN-L0).  *)
(*                                                                          *)
(*  Twin of Lean/Origin.lean, Agda/Origin.agda, Haskell/UMST/Origin.hs.     *)
(*  Four orthogonal judgments: Origin (senseNow / simulate / prior),        *)
(*  Accurate, CoreAdmissible, and HonestSpend (Dignity on device rail).     *)
(*  Zero unproved obligations.                                              *)
(* ======================================================================== *)

From Stdlib Require Import String List QArith QOrderedType Reals Lra.
Require Import UMSTFormal.Core.Gate.
Require Import UMSTFormal.Dignity.
Require Import UMSTFormal.Process.

Import ListNotations.

Section OriginConstitution.

Variable S : Type.

(** Registered sensor reader. *)
Record ReadReg : Type := mkReadReg {
  read_id : string;
  read_fn : unit -> S
}.

(** Registered evolution field over horizon tau in Q. *)
Record FieldReg : Type := mkFieldReg {
  field_id   : string;
  field_step : S -> Q -> S
}.

(** Registered prior density over Q. *)
Record RegisteredPrior : Type := mkRegisteredPrior {
  prior_id      : string;
  prior_pdf     : S -> Q;
  prior_entropy : Q;
  prior_slack   : Q
}.

(** Environment registry context of readers, fields, and priors. *)
Record EnvContext : Type := mkEnvContext {
  ctx_reads  : list ReadReg;
  ctx_fields : list FieldReg;
  ctx_priors : list RegisteredPrior
}.

Definition lookup_read (ctx : EnvContext) (rid : string) : option ReadReg :=
  List.find (fun r => String.eqb (read_id r) rid) (ctx_reads ctx).

Definition lookup_field (ctx : EnvContext) (mid : string) : option FieldReg :=
  List.find (fun f => String.eqb (field_id f) mid) (ctx_fields ctx).

Definition lookup_prior (ctx : EnvContext) (pid : string) : option RegisteredPrior :=
  List.find (fun p => String.eqb (prior_id p) pid) (ctx_priors ctx).

Lemma lookup_read_empty (ctx : EnvContext) (rid : string) :
  ctx_reads ctx = [] -> lookup_read ctx rid = None.
Proof.
  intros H. unfold lookup_read. rewrite H. reflexivity.
Qed.

Lemma lookup_field_empty (ctx : EnvContext) (mid : string) :
  ctx_fields ctx = [] -> lookup_field ctx mid = None.
Proof.
  intros H. unfold lookup_field. rewrite H. reflexivity.
Qed.

Lemma lookup_prior_empty (ctx : EnvContext) (pid : string) :
  ctx_priors ctx = [] -> lookup_prior ctx pid = None.
Proof.
  intros H. unfold lookup_prior. rewrite H. reflexivity.
Qed.

(** Two-rail forecast invoice: evaluating device (compute_j) vs gated body (material_j). *)
Record ForecastInvoice : Type := mkForecastInvoice {
  inv_device : Q;
  inv_body   : Q
}.

Definition invoice_total (inv : ForecastInvoice) : Q :=
  (inv_device inv + inv_body inv)%Q.

(** A forecast of state hat at time t + tau carrying its two-rail invoice. *)
Record Forecast : Type := mkForecast {
  fc_t       : Q;
  fc_tau     : Q;
  fc_hat     : S;
  fc_invoice : ForecastInvoice
}.

(** Grounded initial state for simulate: from a registered reader or prior. *)
Inductive Grounded (ctx : EnvContext) : S -> Prop :=
  | grounded_from_sense : forall rid r,
      lookup_read ctx rid = Some r ->
      Grounded ctx (read_fn r tt)
  | grounded_from_prior : forall pid p seed,
      lookup_prior ctx pid = Some p ->
      (0 < prior_pdf p seed)%Q ->
      Grounded ctx seed.

(** Registered genesis of a forecast: exactly three constructors. *)
Inductive Origin (ctx : EnvContext) (f : Forecast) : Prop :=
  | origin_sense_now : forall rid r,
      lookup_read ctx rid = Some r ->
      (fc_tau f == 0)%Q ->
      fc_hat f = read_fn r tt ->
      Origin ctx f
  | origin_simulate : forall mid fld s0,
      Grounded ctx s0 ->
      lookup_field ctx mid = Some fld ->
      fc_hat f = field_step fld s0 (fc_tau f) ->
      Origin ctx f
  | origin_prior : forall pid p,
      lookup_prior ctx pid = Some p ->
      (0 < prior_pdf p (fc_hat f))%Q ->
      Origin ctx f.

Definition HasRegisteredOrigin (ctx : EnvContext) (f : Forecast) : Prop :=
  Origin ctx f.

Definition Accurate (env : Q -> S) (f : Forecast) : Prop :=
  fc_hat f = env (fc_t f + fc_tau f)%Q.

(** Dispatch licence: registered origin AND CoreAdmissible body transition. *)
Definition licensed_to_dispatch (ctx : EnvContext) (f : Forecast)
    (rho_old rho_new psi_old psi_new : Q) : Prop :=
  HasRegisteredOrigin ctx f /\ core_admissible rho_old rho_new psi_old psi_new.

(** A lucky hit: accurate, zero device spend, and no registered origin. *)
Definition Lucky (ctx : EnvContext) (env : Q -> S) (f : Forecast) : Prop :=
  Accurate env f /\ (inv_device (fc_invoice f) == 0)%Q /\ ~ HasRegisteredOrigin ctx f.

(** An empty context admits no registered origin. *)
Theorem origin_empty_of_empty_ctx (ctx : EnvContext) (f : Forecast) :
  ctx_reads ctx = [] /\ ctx_fields ctx = [] /\ ctx_priors ctx = [] ->
  ~ HasRegisteredOrigin ctx f.
Proof.
  intros [Hr [Hf Hp]] Horig.
  destruct Horig as [rid r Hlookup _ _ | mid fld s0 _ Hlookup _ | pid p Hlookup _].
  - rewrite (lookup_read_empty ctx rid Hr) in Hlookup. discriminate.
  - rewrite (lookup_field_empty ctx mid Hf) in Hlookup. discriminate.
  - rewrite (lookup_prior_empty ctx pid Hp) in Hlookup. discriminate.
Qed.

(** A lucky forecast is never licensed to dispatch matter. *)
Theorem lucky_not_licensed (ctx : EnvContext) (env : Q -> S) (f : Forecast)
    (rho_old rho_new psi_old psi_new : Q) :
  Lucky ctx env f ->
  ~ licensed_to_dispatch ctx f rho_old rho_new psi_old psi_new.
Proof.
  intros [_ [_ Hno]] [Horig _].
  exact (Hno Horig).
Qed.

(** Nonnegative device and body rails give a nonnegative dual-ledger total. *)
Theorem origin_invoice_dual_ledger_nonneg (inv : ForecastInvoice) :
  (0 <= inv_device inv)%Q ->
  (0 <= inv_body inv)%Q ->
  (0 <= invoice_total inv)%Q.
Proof.
  intros Hd Hb. unfold invoice_total.
  apply Qplus_le_compat with (x := 0%Q) (y := inv_device inv) (z := 0%Q) (t := inv_body inv);
    assumption.
Qed.

End OriginConstitution.

(** Rational arithmetic form: zero device spend cannot cover a positive Landauer cost. *)
Theorem lucky_cannot_raise_dignity (device_j delta_mi_bits kT_ln2 : Q) :
  (device_j == 0)%Q ->
  (0 < kT_ln2)%Q ->
  (0 < delta_mi_bits)%Q ->
  ~ (kT_ln2 * delta_mi_bits <= device_j)%Q.
Proof.
  intros Hdev HkT Hbits Hle.
  rewrite Hdev in Hle.
  assert (Hpos : (0 < kT_ln2 * delta_mi_bits)%Q).
  { apply Qmult_lt_0_compat; assumption. }
  apply (Qlt_not_le _ _ Hpos Hle).
Qed.

(** Bridge to UMSTFormal.Dignity: a zero-device-spend claim with positive claimed MI bits
    fails honest_spend and leaves dignity_step unchanged on the device rail. *)
Theorem lucky_dignity_step_unchanged (T : R) (d : Dignity) (c : DignityClaim) :
  (0 < T)%R ->
  (delta_energy_j c = 0)%R ->
  (0 < delta_mi_bits c)%R ->
  dignity_step T d c = value d.
Proof.
  intros HT Hdev Hbits.
  unfold dignity_step.
  destruct (Rle_dec (landauer_joules_per_bit T * delta_mi_bits c) (delta_energy_j c)) as [Hhon | _].
  - exfalso.
    rewrite Hdev in Hhon.
    unfold landauer_joules_per_bit in Hhon.
    assert (Hln2 : (0 < ln 2)%R).
    { rewrite <- ln_1. apply ln_increasing; lra. }
    assert (HkB : (0 < kB)%R) by exact kB_pos.
    assert (Hprod : (0 < kB * T * ln 2 * delta_mi_bits c)%R).
    { apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; assumption | assumption] | assumption]. }
    lra.
  - reflexivity.
Qed.
