(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ======================================================================== *)
(*  UMSTFormal.UnfoldOpenSystemCategory (UNFOLD-OPEN-SYSTEM-CATEGORY)       *)
(*  Twin of Lean/UnfoldOpenSystemCategory.lean. Zero Axiom/Admitted.        *)
(* ======================================================================== *)

From Stdlib Require Import QArith Lqa.
Open Scope Q_scope.

Record OpenStep : Type := mkOpenStep {
  step_v0     : Q;
  step_v1     : Q;
  step_supply : Q
}.

Definition step_admissible (st : OpenStep) : Prop :=
  step_v1 st - step_v0 st <= step_supply st.

Definition id_step (v : Q) : OpenStep :=
  mkOpenStep v v 0.

Definition seq_comp (st1 st2 : OpenStep) : OpenStep :=
  mkOpenStep (step_v0 st1) (step_v1 st2) (step_supply st1 + step_supply st2).

Definition par_comp (st1 st2 : OpenStep) : OpenStep :=
  mkOpenStep (step_v0 st1 + step_v0 st2) (step_v1 st1 + step_v1 st2)
             (step_supply st1 + step_supply st2).

Theorem open_id_admissible (v : Q) :
    step_admissible (id_step v).
Proof.
  unfold step_admissible, id_step; simpl. lra.
Qed.

Theorem open_comp_admissible (st1 st2 : OpenStep)
    (hMatch : step_v1 st1 == step_v0 st2)
    (h1 : step_admissible st1) (h2 : step_admissible st2) :
    step_admissible (seq_comp st1 st2).
Proof.
  unfold step_admissible, seq_comp in *; simpl in *. lra.
Qed.

Theorem open_parallel_admissible (st1 st2 : OpenStep)
    (h1 : step_admissible st1) (h2 : step_admissible st2) :
    step_admissible (par_comp st1 st2).
Proof.
  unfold step_admissible, par_comp in *; simpl in *. lra.
Qed.

Theorem dirac_interconnection_descent (st1 st2 : OpenStep)
    (h1 : step_admissible st1) (h2 : step_admissible st2)
    (hDirac : step_supply st1 + step_supply st2 == 0) :
    step_v1 (par_comp st1 st2) <= step_v0 (par_comp st1 st2).
Proof.
  pose proof (open_parallel_admissible st1 st2 h1 h2) as Hpar.
  unfold step_admissible, par_comp in *; simpl in *. lra.
Qed.

Theorem open_seq_assoc (a b c : OpenStep) :
    step_v0 (seq_comp (seq_comp a b) c) == step_v0 (seq_comp a (seq_comp b c)) /\
    step_v1 (seq_comp (seq_comp a b) c) == step_v1 (seq_comp a (seq_comp b c)) /\
    step_supply (seq_comp (seq_comp a b) c) == step_supply (seq_comp a (seq_comp b c)).
Proof.
  unfold seq_comp; simpl. repeat split; lra.
Qed.
