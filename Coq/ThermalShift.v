(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ======================================================================== *)
(*  UMSTFormal.ThermalShift (FORMAL-THERMAL-SHIFT-PRESERVES-PASSIVITY)      *)
(*  Twin of Lean/ThermalShift.lean. Zero Axiom, Parameter or Admitted.      *)
(* ======================================================================== *)

From Stdlib Require Import QArith Lqa List.
Import ListNotations.
Open Scope Q_scope.

Record PronyArm : Type := mkPronyArm {
  arm_modulus : Q;
  arm_tau     : Q
}.

Inductive ShiftResult (A : Type) : Type :=
  | Shifted : A -> ShiftResult A
  | Refused : ShiftResult A.

Arguments Shifted {A} _.
Arguments Refused {A}.

Definition arm_viscosity (arm : PronyArm) : Q :=
  arm_modulus arm * arm_tau arm.

Definition shift_arm (aT : Q) (arm : PronyArm) : PronyArm :=
  mkPronyArm (arm_modulus arm) (arm_tau arm * aT).

Definition apply_thermal_shift (aT : Q) (arms : list PronyArm) : ShiftResult (list PronyArm) :=
  if Qlt_le_dec 0 aT then Shifted (map (shift_arm aT) arms) else Refused.

Definition arm_dissipation (arm : PronyArm) (rate : Q) : Q :=
  arm_viscosity arm * (rate * rate).

Fixpoint prony_dissipation (pairs : list (PronyArm * Q)) : Q :=
  match pairs with
  | [] => 0
  | (arm, r) :: rest => arm_dissipation arm r + prony_dissipation rest
  end.

Lemma q_sq_nonneg_ts (x : Q) : 0 <= x * x.
Proof.
  destruct (Qlt_le_dec x 0).
  - assert (H : 0 <= (- x) * (- x)) by (apply Qmult_le_0_compat; lra).
    assert (Heq : (- x) * (- x) == x * x) by ring. lra.
  - apply Qmult_le_0_compat; lra.
Qed.

Theorem shift_arm_viscosity_nonneg (aT : Q) (arm : PronyArm)
    (haT : 0 < aT) (hE : 0 <= arm_modulus arm) (hTau : 0 <= arm_tau arm) :
    0 <= arm_viscosity (shift_arm aT arm).
Proof.
  unfold arm_viscosity, shift_arm; simpl.
  apply Qmult_le_0_compat; [exact hE |].
  apply Qmult_le_0_compat; lra.
Qed.

Theorem shift_arm_viscosity_scales (aT : Q) (arm : PronyArm) :
    arm_viscosity (shift_arm aT arm) == aT * arm_viscosity arm.
Proof.
  unfold arm_viscosity, shift_arm; simpl. ring.
Qed.

Theorem shift_prony_dissipation_nonneg (aT : Q) (haT : 0 < aT)
    (pairs : list (PronyArm * Q))
    (hPass : forall p, In p pairs -> 0 <= arm_modulus (fst p) /\ 0 <= arm_tau (fst p)) :
    0 <= prony_dissipation (map (fun p => (shift_arm aT (fst p), snd p)) pairs).
Proof.
  induction pairs as [| [arm r] rest IH]; simpl; [lra |].
  assert (Hhead : 0 <= arm_modulus arm /\ 0 <= arm_tau arm).
  { exact (hPass (arm, r) (or_introl eq_refl)). }
  destruct Hhead as [hE hTau].
  assert (Hvis : 0 <= arm_viscosity (shift_arm aT arm))
    by (apply shift_arm_viscosity_nonneg; assumption).
  assert (Hdiss : 0 <= arm_dissipation (shift_arm aT arm) r).
  { unfold arm_dissipation. apply Qmult_le_0_compat; [exact Hvis | apply q_sq_nonneg_ts]. }
  assert (Htail : 0 <= prony_dissipation (map (fun p => (shift_arm aT (fst p), snd p)) rest)).
  { apply IH. intros p hp. exact (hPass p (or_intror hp)). }
  lra.
Qed.

Theorem nonpositive_shift_refused (aT : Q) (arms : list PronyArm) (hLe : aT <= 0) :
    apply_thermal_shift aT arms = Refused.
Proof.
  unfold apply_thermal_shift.
  destruct (Qlt_le_dec 0 aT); [lra | reflexivity].
Qed.
