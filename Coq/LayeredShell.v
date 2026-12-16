(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ======================================================================== *)
(*  UMSTFormal.LayeredShell (FORMAL-LAYERED-SHELL-TRANSITION) — instance    *)
(*  theorem template: a layered shell compressed by a membrane is a         *)
(*  SecondLaw transition through the passive route when each layer's free   *)
(*  energy psi is convex in thickness (twin of Lean/LayeredShell.lean).     *)
(*                                                                          *)
(*  Zero Axiom, Parameter or Admitted.                                      *)
(* ======================================================================== *)

From Stdlib Require Import QArith Lqa List.
Import ListNotations.
Require Import UMSTFormal.Compat.Gate UMSTFormal.Process UMSTFormal.Convex.PassiveRoute
               UMSTFormal.ConvexPhiChannels.

Open Scope Q_scope.

(** A single layer whose free energy psi is convex in thickness t (supporting-line form). *)
Record ThicknessConvexLayer : Type := mkThicknessConvexLayer {
  layer_psi : Q -> Q;
  layer_dpsi : Q -> Q;
  layer_convex : forall t1 t2, layer_psi t1 + layer_dpsi t1 * (t2 - t1) <= layer_psi t2
}.

(** Secant-tangent upper bound for a thickness-convex layer:
    psi(tNew) - psi(tOld) <= dpsi(tNew) * (tNew - tOld). *)
Theorem layer_convex_step_bound (L : ThicknessConvexLayer) (tOld tNew : Q) :
  layer_psi L tNew - layer_psi L tOld <= layer_dpsi L tNew * (tNew - tOld).
Proof.
  pose proof (layer_convex L tNew tOld) as h.
  setoid_replace (layer_dpsi L tNew * (tOld - tNew))
    with (- (layer_dpsi L tNew * (tNew - tOld))) in h by ring.
  lra.
Qed.

(** One layer's compression step: layer specification plus old and new thicknesses. *)
Record LayerStep : Type := mkLayerStep {
  step_layer : ThicknessConvexLayer;
  step_t_old : Q;
  step_t_new : Q
}.

(** Total pre-step free energy of the layered shell. *)
Fixpoint shellFreeEnergyOld (ls : list LayerStep) : Q :=
  match ls with
  | [] => 0
  | s :: rest => layer_psi (step_layer s) (step_t_old s) + shellFreeEnergyOld rest
  end.

(** Total post-step free energy of the layered shell. *)
Fixpoint shellFreeEnergyNew (ls : list LayerStep) : Q :=
  match ls with
  | [] => 0
  | s :: rest => layer_psi (step_layer s) (step_t_new s) + shellFreeEnergyNew rest
  end.

(** Membrane compressive traction work evaluated at post-step thicknesses. *)
Fixpoint membraneTractionWork (ls : list LayerStep) : Q :=
  match ls with
  | [] => 0
  | s :: rest =>
      layer_dpsi (step_layer s) (step_t_new s) * (step_t_new s - step_t_old s) +
      membraneTractionWork rest
  end.

(** Summing convexity across all layers bounds the total free-energy change by traction work. *)
Theorem layered_shell_convex_sum (ls : list LayerStep) :
  shellFreeEnergyNew ls - shellFreeEnergyOld ls <= membraneTractionWork ls.
Proof.
  induction ls as [| s rest IH].
  - simpl. lra.
  - simpl.
    pose proof (layer_convex_step_bound (step_layer s) (step_t_old s) (step_t_new s)) as hs.
    lra.
Qed.

(** Instance theorem template (passive route): a layered shell compressed by a membrane with
    free energy convex in thickness and non-negative dissipation D is a SecondLaw transition. *)
Theorem layered_shell_membrane_transition (ls : list LayerStep) (D : Q)
    (old new : ThermodynamicState) :
  density new - density old <= delta_mass ->
  density old - density new <= delta_mass ->
  free_energy old == shellFreeEnergyOld ls ->
  free_energy new == shellFreeEnergyNew ls ->
  0 <= D ->
  membraneTractionWork ls + D <= 0 ->
  SecondLaw transition (thermodynamic old new).
Proof.
  intros hm1 hm2 hOld hNew hD hMem.
  pose proof (layered_shell_convex_sum ls) as hsum.
  assert (hbal : (free_energy new - free_energy old) + D <= 0) by lra.
  exact (inequality_secondLaw D old new
    (mkPassiveGsmEnergyInequality D old new hm1 hm2 hD hbal)).
Qed.

(** Multi-channel layered shell transition: composing directly with ConvexPhiChannels.multi_secondLaw. *)
Theorem layered_shell_multichannel_transition (ls : list LayerStep)
    (chs : list (GsmDissipationPotential * Q)) (old new : ThermodynamicState) :
  density new - density old <= delta_mass ->
  density old - density new <= delta_mass ->
  free_energy old == shellFreeEnergyOld ls ->
  free_energy new == shellFreeEnergyNew ls ->
  membraneTractionWork ls + multiDissipationPower chs <= 0 ->
  SecondLaw transition (thermodynamic old new).
Proof.
  intros hm1 hm2 hOld hNew hMem.
  exact (layered_shell_membrane_transition ls (multiDissipationPower chs) old new
    hm1 hm2 hOld hNew (multi_dissipation_nonneg chs) hMem).
Qed.
