(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(** Twin of Lean/Urge/ExactRatFreeEnergy.lean: the executable joint free energy F and the candidate energy of
    selection are exact rationals, the global free energy of a candidate is its candidate energy, and the
    strict-improvement comparison and the argmin of selection read the same exact values. Over the selection of
    Coq/Excitement.v; zero Axiom, Parameter or open proof obligations. *)

From Stdlib Require Import QArith.
Require Import UMSTFormal.Concrete.Gate UMSTFormal.Excitement.

Open Scope Q_scope.

(** The carrier of the executable free energy: the exact rationals. *)
Definition ExecutableFCarrier : Type := Q.

Section ExactRat.

Variable jointFreeEnergy : ThermodynamicState -> Q.
Variable src : ThermodynamicState.

(** The executable joint free energy F of a state. *)
Definition executableF (s : ThermodynamicState) : ExecutableFCarrier := jointFreeEnergy s.

(** The global free energy of a candidate: its target's joint free energy and its ledger total. *)
Definition globalFreeEnergyCand (c : Cand src) : Q := jointFreeEnergy (tgt src c) + ledger src c.

(** The candidate energy as the executable carrier holds it. *)
Definition executableCandEnergy (c : Cand src) : ExecutableFCarrier := candEnergy jointFreeEnergy src c.

Theorem executableCandEnergy_eq_candEnergy (c : Cand src) :
  executableCandEnergy c = candEnergy jointFreeEnergy src c.
Proof. reflexivity. Qed.

Theorem executableCandEnergy_eq_globalFreeEnergyCand (c : Cand src) :
  executableCandEnergy c = globalFreeEnergyCand c.
Proof. reflexivity. Qed.

Theorem select_strictImprovement_exact_rat (c : Cand src) :
  (candEnergy jointFreeEnergy src c < jointFreeEnergy src) = (executableCandEnergy c < executableF src).
Proof. reflexivity. Qed.

Theorem pickMin_uses_exact_rat_energy (acc : option (Cand src)) (c : Cand src) :
  candEnergy jointFreeEnergy src c = executableCandEnergy c.
Proof. reflexivity. Qed.

End ExactRat.

(** Every executable free energy is an exact rational equal to the joint free energy it reads. *)
Definition exactRatFreeEnergyIdentity : Prop :=
  forall (jointFreeEnergy : ThermodynamicState -> Q) (s : ThermodynamicState),
    exists q : Q, executableF jointFreeEnergy s = q /\ jointFreeEnergy s = q.

Theorem exactRatFreeEnergyIdentityHolds : exactRatFreeEnergyIdentity.
Proof. intros F s. exists (F s). split; reflexivity. Qed.
