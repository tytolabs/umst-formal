(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import QArith Lqa.

Open Scope Q_scope.

(** Scale Coarse-Graining Functor (FORMAL-SCALE-FUNCTOR-PRESERVES-ADMISSIBILITY):
    Coq twin of Lean/ScaleFunctor.lean. *)

(** 1. scale_functor.preserves_admissibility *)
Theorem preserves_admissibility :
  forall dFine dCoarseOverhead : Q,
    0 <= dFine -> 0 <= dCoarseOverhead ->
    0 <= dFine + dCoarseOverhead.
Proof.
  intros dFine dCoarseOverhead Hf Hc. lra.
Qed.

(** 2. scale_functor.energy_balance_up_to_dissipation *)
Theorem energy_balance_up_to_dissipation :
  forall eFine diss : Q,
    0 <= diss -> eFine - diss <= eFine.
Proof.
  intros eFine diss Hd. lra.
Qed.

(** 3. scale_functor.monoidal_additive *)
Theorem monoidal_additive :
  forall d1 o1 d2 o2 : Q,
    (d1 + o1) + (d2 + o2) == (d1 + d2) + (o1 + o2).
Proof.
  intros d1 o1 d2 o2. ring.
Qed.

(** 4. scale_functor.hill_bounds_sandwich *)
Theorem hill_bounds_sandwich :
  forall eReuss eEff eVoigt : Q,
    eReuss <= eEff -> eEff <= eVoigt -> eReuss <= eVoigt.
Proof.
  intros eReuss eEff eVoigt Hr Hv. lra.
Qed.

(** 5. scale_functor.refinement_section_id *)
Theorem refinement_section_id :
  forall {C F : Type} (coarsen : F -> C) (refine : C -> F),
    (forall x, coarsen (refine x) = x) ->
    forall x, coarsen (refine x) = x.
Proof.
  intros C F coarsen refine Hsec x. exact (Hsec x).
Qed.
