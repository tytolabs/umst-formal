(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ======================================================================== *)
(*  UMSTFormal.ConvexPhiChannels — multi-channel convex dissipation,        *)
(*  passive inequality balance, supplied-power inequality balance, and      *)
(*  Prony viscoelastic arms, all closed through the passive .transition     *)
(*  route of SecondLaw (twin of Lean/ConvexPhiChannels.lean).               *)
(*                                                                          *)
(*  Zero Axiom, Parameter or Admitted.                                      *)
(* ======================================================================== *)

From Stdlib Require Import QArith Lqa List.
Import ListNotations.
Require Import UMSTFormal.Compat.Gate UMSTFormal.Process UMSTFormal.Convex.PassiveRoute.

Open Scope Q_scope.

(** Helper: every rational square is non-negative. *)
Lemma q_sq_nonneg (x : Q) : 0 <= x * x.
Proof.
  destruct (Qlt_le_dec x 0) as [hx | hx].
  - assert (hneg : 0 <= - x) by lra.
    assert (heq : x * x == (- x) * (- x)) by ring.
    rewrite heq. apply Qmult_le_0_compat; exact hneg.
  - apply Qmult_le_0_compat; exact hx.
Qed.

(** Total dissipation power across a finite list of (channel, rate) pairs. *)
Fixpoint multiDissipationPower (chs : list (GsmDissipationPotential * Q)) : Q :=
  match chs with
  | [] => 0
  | (P, x) :: rest => dissipationPower P x + multiDissipationPower rest
  end.

(** Every channel is convex, non-negative and pinned at zero, so total power is non-negative. *)
Theorem multi_dissipation_nonneg (chs : list (GsmDissipationPotential * Q)) :
  0 <= multiDissipationPower chs.
Proof.
  induction chs as [| [P x] rest IH].
  - simpl. lra.
  - simpl. pose proof (convex_phi_dissipation_nonneg P x) as hp. lra.
Qed.

(** Passive inequality energy balance: mass condition, 0 <= D, and Delta psi + D <= 0. *)
Record PassiveGsmEnergyInequality (D : Q) (old new : ThermodynamicState) : Prop :=
  mkPassiveGsmEnergyInequality {
    ineq_mass_hi : density new - density old <= delta_mass;
    ineq_mass_lo : density old - density new <= delta_mass;
    ineq_d_nonneg : 0 <= D;
    ineq_balance : (free_energy new - free_energy old) + D <= 0
  }.

(** The passive inequality balance is a transition instance of the second law. *)
Theorem inequality_secondLaw (D : Q) (old new : ThermodynamicState) :
  PassiveGsmEnergyInequality D old new ->
  SecondLaw transition (thermodynamic old new).
Proof.
  intros [hm1 hm2 hd hb].
  exact (passive_inequality_secondLaw D old new hm1 hm2 hd hb).
Qed.

(** Supplied power P with Delta psi + D <= P and P <= D still descends: dissipation covers supply. *)
Theorem supplied_inequality_secondLaw (D P : Q) (old new : ThermodynamicState) :
  density new - density old <= delta_mass ->
  density old - density new <= delta_mass ->
  (free_energy new - free_energy old) + D <= P ->
  P <= D ->
  SecondLaw transition (thermodynamic old new).
Proof.
  intros hm1 hm2 hb hcover.
  apply (passive_inequality_secondLaw 0 old new hm1 hm2); lra.
Qed.

(** Several convex dissipation channels under the passive inequality balance satisfy the second law. *)
Theorem multi_secondLaw (chs : list (GsmDissipationPotential * Q)) (old new : ThermodynamicState) :
  density new - density old <= delta_mass ->
  density old - density new <= delta_mass ->
  (free_energy new - free_energy old) + multiDissipationPower chs <= 0 ->
  SecondLaw transition (thermodynamic old new).
Proof.
  intros hm1 hm2 hb.
  apply (inequality_secondLaw (multiDissipationPower chs) old new).
  exact (mkPassiveGsmEnergyInequality _ _ _ hm1 hm2 (multi_dissipation_nonneg chs) hb).
Qed.

(** One Maxwell (Prony) arm with modulus E >= 0 and relaxation time tau >= 0:
    viscosity eta = E * tau and potential phi(x) = (1/2) * eta * x^2. *)
Definition pronyPotential (E tau : Q) (hE : 0 <= E) (htau : 0 <= tau) : GsmDissipationPotential.
Proof.
  refine (mkGsmDissipationPotential
    (fun x => (1 # 2) * (E * tau) * (x * x))
    (fun x => (E * tau) * x)
    _ _ _).
  - intros x y.
    assert (heta : 0 <= E * tau) by (apply Qmult_le_0_compat; assumption).
    assert (hsq : 0 <= (y - x) * (y - x)) by apply q_sq_nonneg.
    assert (hdiff : 0 <= (1 # 2) * (E * tau) * ((y - x) * (y - x))).
    { apply Qmult_le_0_compat; [apply Qmult_le_0_compat; [lra | exact heta] | exact hsq]. }
    assert (halg : (1 # 2) * (E * tau) * (y * y) -
                   ((1 # 2) * (E * tau) * (x * x) + (E * tau) * x * (y - x)) ==
                   (1 # 2) * (E * tau) * ((y - x) * (y - x))) by ring.
    lra.
  - intros x.
    assert (heta : 0 <= E * tau) by (apply Qmult_le_0_compat; assumption).
    assert (hsq : 0 <= x * x) by apply q_sq_nonneg.
    apply Qmult_le_0_compat; [apply Qmult_le_0_compat; [lra | exact heta] | exact hsq].
  - ring.
Defined.

(** The arm's dissipation power is eta * x^2 = E * tau * x^2. *)
Theorem prony_dissipationPower_eq (E tau : Q) (hE : 0 <= E) (htau : 0 <= tau) (x : Q) :
  dissipationPower (pronyPotential E tau hE htau) x == E * tau * (x * x).
Proof.
  unfold dissipationPower. simpl. ring.
Qed.

(** Total Prony dissipation power over a finite list of (E, tau, x) arms. *)
Fixpoint pronyDissipationPower (arms : list (Q * Q * Q)) : Q :=
  match arms with
  | [] => 0
  | (E, tau, x) :: rest => E * tau * (x * x) + pronyDissipationPower rest
  end.

(** Prony dissipation is non-negative: sum_i E_i * tau_i * x_i^2 >= 0 for E_i >= 0, tau_i >= 0. *)
Theorem prony_dissipation_nonneg (arms : list (Q * Q * Q)) :
  Forall (fun '(E, tau, _) => 0 <= E /\ 0 <= tau) arms ->
  0 <= pronyDissipationPower arms.
Proof.
  intros hall. induction hall as [| [[E tau] x] rest [hE htau] _ IH].
  - simpl. lra.
  - simpl.
    pose proof (convex_phi_dissipation_nonneg (pronyPotential E tau hE htau) x) as hpow.
    rewrite (prony_dissipationPower_eq E tau hE htau x) in hpow.
    lra.
Qed.

(** A viscoelastic step with Prony arms under the passive inequality balance satisfies SecondLaw. *)
Theorem prony_secondLaw (arms : list (Q * Q * Q)) (old new : ThermodynamicState) :
  Forall (fun '(E, tau, _) => 0 <= E /\ 0 <= tau) arms ->
  density new - density old <= delta_mass ->
  density old - density new <= delta_mass ->
  (free_energy new - free_energy old) + pronyDissipationPower arms <= 0 ->
  SecondLaw transition (thermodynamic old new).
Proof.
  intros hall hm1 hm2 hb.
  apply (inequality_secondLaw (pronyDissipationPower arms) old new).
  exact (mkPassiveGsmEnergyInequality _ _ _ hm1 hm2 (prony_dissipation_nonneg arms hall) hb).
Qed.
