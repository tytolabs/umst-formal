(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ===================================================================== *)
(*  UMST-Formal: Composite/Sandwich.v                                     *)
(*                                                                        *)
(*  Twin of Lean/Composite/Sandwich.lean over exact rationals: the face   *)
(*  integral of a sandwich panel as an identity of polynomial             *)
(*  antiderivatives, the energy-equivalent shear stiffness of a uniformly *)
(*  sheared core (two Definitions, no SecondLaw case in their            *)
(*  statements), and the passive bounds D, S >= 0 of the elastic energy   *)
(*  (a Bound by SecondLaw through the passive route). Zero Axiom,         *)
(*  Parameter or Admitted.                                                *)
(* ===================================================================== *)

From Stdlib Require Import QArith Qfield Lqa.
Require Import UMSTFormal.Compat.Gate UMSTFormal.Process UMSTFormal.Convex.PassiveRoute.
Require Import UMSTFormal.Constants.SecondLawElastic.

Open Scope Q_scope.

(** The antiderivative z^3/3 of z^2. *)
Definition antiderivSq (z : Q) : Q := (z * z * z) / 3.

(** Bending rigidity per unit width of two faces of thickness t and modulus E at distance d between centres. *)
Definition bendingRigidity (E t d : Q) : Q := E * t * (d * d) / 2 + E * (t * t * t) / 6.

(** Shear stiffness per unit width of a core of thickness tc and shear modulus G between faces d apart. *)
Definition shearStiffness (G d tc : Q) : Q := G * (d * d) / tc.

(** Face integral (sandwich.face_integral). *)
Theorem face_integral (E t d : Q) :
  2 * E * (antiderivSq (d / 2 + t / 2) - antiderivSq (d / 2 - t / 2)) == bendingRigidity E t d.
Proof. unfold antiderivSq, bendingRigidity. field. Qed.

(** Shear energy equivalence (sandwich.shear_energy_equivalent): the core energy at the stress Q/d equals Q^2/(2S). *)
Theorem shear_energy_equivalent (G d tc q : Q) :
  ~ G == 0 -> ~ d == 0 -> ~ tc == 0 ->
  ((q / d) * (q / d)) * tc / (2 * G) == (q * q) / (2 * shearStiffness G d tc).
Proof.
  intros hG hd htc. unfold shearStiffness.
  field. repeat split; assumption.
Qed.

Lemma sq_nonneg (x : Q) : 0 <= x * x.
Proof. destruct (Qlt_le_dec x 0) as [h|h]; nra. Qed.

Lemma mul_nonneg (a b : Q) : 0 <= a -> 0 <= b -> 0 <= a * b.
Proof. intros ha hb. apply Qmult_le_0_compat; assumption. Qed.

(** The elastic energy of curvature k and shear strain g. *)
Definition psi (D S k g : Q) : Q := (1#2) * D * (k * k) + (1#2) * S * (g * g).

Lemma psi_zero (D S : Q) : psi D S 0 0 == 0.
Proof. unfold psi. ring. Qed.

(** The convexity gap of psi. *)
Lemma psi_convex_gap (D S l k1 g1 k2 g2 : Q) :
  l * psi D S k1 g1 + (1 - l) * psi D S k2 g2 - psi D S (l * k1 + (1 - l) * k2) (l * g1 + (1 - l) * g2)
  == l * (1 - l) / 2 * (D * ((k1 - k2) * (k1 - k2)) + S * ((g1 - g2) * (g1 - g2))).
Proof. unfold psi. field. Qed.

(** Convexity: for D, S >= 0 and 0 <= l <= 1, psi lies below its chords. *)
Theorem psi_convex (D S l k1 g1 k2 g2 : Q) :
  0 <= D -> 0 <= S -> 0 <= l -> l <= 1 ->
  psi D S (l * k1 + (1 - l) * k2) (l * g1 + (1 - l) * g2) <= l * psi D S k1 g1 + (1 - l) * psi D S k2 g2.
Proof.
  intros hD hS hl0 hl1.
  pose proof (psi_convex_gap D S l k1 g1 k2 g2) as h.
  assert (hd : 0 <= D * ((k1 - k2) * (k1 - k2))) by (apply mul_nonneg; [exact hD | apply sq_nonneg]).
  assert (hs : 0 <= S * ((g1 - g2) * (g1 - g2))) by (apply mul_nonneg; [exact hS | apply sq_nonneg]).
  assert (hl : 0 <= l * (1 - l)) by (apply mul_nonneg; lra).
  assert (hg : 0 <= l * (1 - l) / 2 * (D * ((k1 - k2) * (k1 - k2)) + S * ((g1 - g2) * (g1 - g2)))).
  { assert (0 <= l * (1 - l) / 2) by (apply Qle_shift_div_l; lra). apply mul_nonneg; [lra | lra]. }
  lra.
Qed.

(** Signs: for E, G >= 0, t >= 0 and tc > 0, D and S are non-negative. *)
Theorem bending_shear_nonneg (E G t d tc : Q) :
  0 <= E -> 0 <= G -> 0 <= t -> 0 < tc ->
  0 <= bendingRigidity E t d /\ 0 <= shearStiffness G d tc.
Proof.
  intros hE hG ht htc. unfold bendingRigidity, shearStiffness. split.
  - assert (h1 : 0 <= E * t * (d * d)) by (apply mul_nonneg; [apply mul_nonneg; assumption | apply sq_nonneg]).
    assert (h2 : 0 <= E * (t * t * t)) by (apply mul_nonneg; [assumption | apply mul_nonneg; [apply sq_nonneg | assumption]]).
    assert (h3 : 0 <= E * t * (d * d) / 2) by (apply Qle_shift_div_l; lra).
    assert (h4 : 0 <= E * (t * t * t) / 6) by (apply Qle_shift_div_l; lra).
    lra.
  - apply Qle_shift_div_l; [exact htc | ]. assert (0 <= G * (d * d)) by (apply mul_nonneg; [assumption | apply sq_nonneg]). lra.
Qed.

(** Backward: a panel whose energy relaxes passively from every curvature and shear strain has D, S >= 0. *)
Theorem bending_shear_nonneg_of_secondLaw (rho rho' D S : Q) :
  (forall k g, SecondLaw transition (relaxation rho rho' (psi D S k g))) -> 0 <= D /\ 0 <= S.
Proof.
  intros h. apply (twoMode_stiffness_nonneg rho rho' D S).
  intros x y. exact (h x y).
Qed.

(** Forward: with D, S >= 0 the relaxation of psi to the natural state is a SecondLaw step inside the mass ball. *)
Theorem relaxation_secondLaw (rho rho' D S k g : Q) :
  0 <= D -> 0 <= S -> rho' - rho <= delta_mass -> rho - rho' <= delta_mass ->
  SecondLaw transition (relaxation rho rho' (psi D S k g)).
Proof.
  intros hD hS h1 h2. unfold relaxation.
  apply (proj2 (passive_secondLaw_iff _ (mkState rho (psi D S k g) 0 0) (mkState rho' 0 0 0)
    (passiveBalance_released (mkState rho (psi D S k g) 0 0) (mkState rho' 0 0 0) h1 h2))).
  simpl. unfold psi.
  assert (0 <= D * (k * k)) by (apply mul_nonneg; [assumption | apply sq_nonneg]).
  assert (0 <= S * (g * g)) by (apply mul_nonneg; [assumption | apply sq_nonneg]).
  lra.
Qed.

(** Passive bounds (sandwich.passive_bounds): psi vanishes at the natural state; for D, S >= 0 it lies below its
    chords; E, G >= 0, t >= 0 and tc > 0 give D, S >= 0; inside the mass ball the relaxation of psi is a SecondLaw
    step when D, S >= 0; and a panel whose energy relaxes passively from every curvature and shear strain has
    D >= 0 and S >= 0. *)
Theorem passive_bounds (rho rho' D S : Q) :
  psi D S 0 0 == 0 /\
  (0 <= D -> 0 <= S -> forall l k1 g1 k2 g2, 0 <= l -> l <= 1 ->
    psi D S (l * k1 + (1 - l) * k2) (l * g1 + (1 - l) * g2) <= l * psi D S k1 g1 + (1 - l) * psi D S k2 g2) /\
  (forall E G t d tc, 0 <= E -> 0 <= G -> 0 <= t -> 0 < tc ->
    0 <= bendingRigidity E t d /\ 0 <= shearStiffness G d tc) /\
  (0 <= D -> 0 <= S -> forall k g, rho' - rho <= delta_mass -> rho - rho' <= delta_mass ->
    SecondLaw transition (relaxation rho rho' (psi D S k g))) /\
  ((forall k g, SecondLaw transition (relaxation rho rho' (psi D S k g))) -> 0 <= D /\ 0 <= S).
Proof.
  refine (conj (psi_zero D S) (conj _ (conj _ (conj _ _)))).
  - intros hD hS l k1 g1 k2 g2 hl0 hl1. exact (psi_convex D S l k1 g1 k2 g2 hD hS hl0 hl1).
  - intros E G t d tc hE hG ht htc. exact (bending_shear_nonneg E G t d tc hE hG ht htc).
  - intros hD hS k g h1 h2. exact (relaxation_secondLaw rho rho' D S k g hD hS h1 h2).
  - intros h. exact (bending_shear_nonneg_of_secondLaw rho rho' D S h).
Qed.
