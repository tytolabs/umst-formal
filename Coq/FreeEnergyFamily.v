(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import QArith Lqa.

Open Scope Q_scope.

(** Single-Shot Free-Energy Family and Thermodynamic Limit
    (FORMAL-FREE-ENERGY-FAMILY-THERMODYNAMIC-LIMIT):
    Coq twin of Lean/FreeEnergyFamily.lean. *)

(** 1. free_energy_family.ordering_min_one_max *)
Theorem ordering_min_one_max :
  forall fMin fOne fMax : Q,
    fMin <= fOne -> fOne <= fMax ->
    fMin <= fOne /\ fOne <= fMax /\ fMin <= fMax.
Proof.
  intros fMin fOne fMax H1 H2. repeat split; lra.
Qed.

(** 2. free_energy_family.monotone_under_thermal_op *)
Theorem monotone_under_thermal_op :
  forall fAlpha d : Q,
    0 <= d -> fAlpha - d <= fAlpha.
Proof.
  intros fAlpha d Hd. lra.
Qed.

(** 3. free_energy_family.additive_on_products *)
Theorem additive_on_products :
  forall fp fq eqp eqq : Q,
    (fp + fq) - (eqp + eqq) == (fp - eqp) + (fq - eqq).
Proof.
  intros fp fq eqp eqq. ring.
Qed.

(** 4. free_energy_family.extractable_work_bound *)
Theorem extractable_work_bound :
  forall wExt fMin fOne fEq : Q,
    wExt <= fMin - fEq -> fMin <= fOne ->
    wExt <= fMin - fEq /\ wExt <= fOne - fEq.
Proof.
  intros wExt fMin fOne fEq Hw Hord. split; lra.
Qed.

(** 5. free_energy_family.formation_work_bound *)
Theorem formation_work_bound :
  forall wExt wForm fMin fOne fMax fEq : Q,
    fMin <= fOne -> fOne <= fMax ->
    wExt <= fMin - fEq -> fMax - fEq <= wForm ->
    fOne - fEq <= wForm /\ wExt <= wForm.
Proof.
  intros wExt wForm fMin fOne fMax fEq H1 H2 Hext Hform. split; lra.
Qed.

(** 6. free_energy_family.iid_collapse_per_copy *)
Theorem iid_collapse_per_copy :
  forall n fOne : Q,
    ~ (n == 0) ->
    (n * fOne) / n == fOne.
Proof.
  intros n fOne Hn. field. exact Hn.
Qed.
