(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(**
  ShapeAdmissibleRegion (FORMAL-SHAPE-ADMISSIBLE-REGION):
  Exact rational Coq twin of Lean/ShapeAdmissibleRegion.lean,
  Agda/ShapeAdmissibleRegion.agda, and Haskell/UMST/ShapeAdmissibleRegion.hs.
    1. `residual_sublevel_admissible` + `passive_residual_secondLaw`
    2. `frep_intersect_iff_conjunction`
    3. `frep_union_iff_disjunction`
    4. `sdf_lipschitz_and_boundary`
*)

From Stdlib Require Import QArith Qminmax Qabs Lqa.
Require Import UMSTFormal.Compat.Gate UMSTFormal.Process UMSTFormal.Convex.PassiveRoute.

Open Scope Q_scope.

Definition second_law_residual (dF wIn kBTI : Q) : Q := dF - wIn - kBTI.
Definition in_frep_solid (r : Q) : Prop := r <= 0.
Definition frep_intersect (r1 r2 : Q) : Q := Qmax r1 r2.
Definition frep_union (r1 r2 : Q) : Q := Qmin r1 r2.

(** 1. `shape.residual_sublevel_admissible` *)
Theorem residual_sublevel_admissible (dF wIn kBTI : Q) :
  in_frep_solid (second_law_residual dF wIn kBTI) <-> dF <= wIn + kBTI.
Proof.
  unfold in_frep_solid, second_law_residual. split; lra.
Qed.

Theorem passive_residual_secondLaw (old new_ : ThermodynamicState) :
  density new_ - density old <= delta_mass ->
  density old - density new_ <= delta_mass ->
  in_frep_solid (second_law_residual (free_energy new_ - free_energy old) 0 0) ->
  SecondLaw transition (thermodynamic old new_).
Proof.
  intros Hm1 Hm2 Hr.
  unfold in_frep_solid, second_law_residual in Hr.
  exact (passive_inequality_secondLaw 0 old new_ Hm1 Hm2 (Qle_refl 0) (ltac:(lra))).
Qed.

(** 2. `shape.frep_intersect_iff_conjunction` *)
Theorem frep_intersect_iff_conjunction (r1 r2 : Q) :
  in_frep_solid (frep_intersect r1 r2) <-> in_frep_solid r1 /\ in_frep_solid r2.
Proof.
  unfold in_frep_solid, frep_intersect.
  split.
  - intro H. split.
    + apply Qle_trans with (y := Qmax r1 r2); [apply Q.le_max_l | exact H].
    + apply Qle_trans with (y := Qmax r1 r2); [apply Q.le_max_r | exact H].
  - intros [H1 H2]. apply Q.max_lub; assumption.
Qed.

(** 3. `shape.frep_union_iff_disjunction` *)
Theorem frep_union_iff_disjunction (r1 r2 : Q) :
  in_frep_solid (frep_union r1 r2) <-> in_frep_solid r1 \/ in_frep_solid r2.
Proof.
  unfold in_frep_solid, frep_union.
  split.
  - intro H. destruct (Qlt_le_dec r1 r2) as [Hlt | Hge].
    + left. rewrite Q.min_l in H by lra. exact H.
    + right. rewrite Q.min_r in H by lra. exact H.
  - intros [H1 | H2].
    + apply Qle_trans with (y := r1); [apply Q.le_min_l | exact H1].
    + apply Qle_trans with (y := r2); [apply Q.le_min_r | exact H2].
Qed.

Record SignedDistance (X : Type) : Type := mkSignedDistance {
  sd_dist       : X -> X -> Q;
  sd_sdf        : X -> Q;
  sd_boundary   : X -> Prop;
  sd_lipschitz  : forall x y, Qabs (sd_sdf x - sd_sdf y) <= sd_dist x y;
  sd_zero_iff   : forall x, sd_sdf x == 0 <-> sd_boundary x;
}.

Arguments sd_dist {X} _ _ _.
Arguments sd_sdf {X} _ _.
Arguments sd_boundary {X} _ _.
Arguments sd_lipschitz {X} _ _ _.
Arguments sd_zero_iff {X} _ _.

(** 4. `shape.sdf_lipschitz_and_boundary` *)
Theorem sdf_lipschitz_and_boundary {X : Type} (S : SignedDistance X) (x y : X) :
  Qabs (sd_sdf S x - sd_sdf S y) <= sd_dist S x y /\
  (sd_sdf S x == 0 <-> sd_boundary S x) /\
  (sd_sdf S x + sd_dist S x y <= 0 -> in_frep_solid (sd_sdf S y)).
Proof.
  split; [exact (sd_lipschitz S x y) |].
  split; [exact (sd_zero_iff S x) |].
  intro Hstep. unfold in_frep_solid.
  pose proof (Qabs_Qle_condition (sd_sdf S x - sd_sdf S y) (sd_dist S x y)) as [Hcond _].
  pose proof (Hcond (sd_lipschitz S x y)) as [Hl _].
  lra.
Qed.
