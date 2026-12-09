(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(**
  KleisliSaga (FORMAL-KLEISLI-SHORT-CIRCUIT-SAGA):
  Exact Coq twin of Lean/KleisliSaga.lean, Agda/KleisliSaga.agda,
  and Haskell/UMST/KleisliSaga.hs.
    1. `short_circuit_first_refusal`
    2. `act_then_undo_is_id`
*)

From Stdlib Require Import List.
Import ListNotations.

Inductive StageResult (E S : Type) : Type :=
  | SROk : S -> StageResult E S
  | SRRefused : E -> StageResult E S.

Arguments SROk {E S} _.
Arguments SRRefused {E S} _.

Definition bind_stage {E A B : Type} (r : StageResult E A) (f : A -> StageResult E B) : StageResult E B :=
  match r with
  | SROk a => f a
  | SRRefused e => SRRefused e
  end.

Definition kleisli_comp {E A B C : Type}
  (f : A -> StageResult E B) (g : B -> StageResult E C) (a : A) : StageResult E C :=
  bind_stage (f a) g.

Fixpoint run_stages {E S : Type} (fs : list (S -> StageResult E S)) (r : StageResult E S) : StageResult E S :=
  match fs with
  | [] => r
  | f :: rest => run_stages rest (bind_stage r f)
  end.

(** 1. `kleisli_saga.short_circuit_first_refusal` *)
Theorem short_circuit_first_refusal {E S : Type}
  (f g : S -> StageResult E S) (rest : list (S -> StageResult E S))
  (s : S) (e : E) (Hf : f s = SRRefused e) :
  kleisli_comp f g s = SRRefused e /\
  run_stages rest (SRRefused e) = SRRefused e.
Proof.
  split.
  - unfold kleisli_comp, bind_stage. rewrite Hf. reflexivity.
  - induction rest as [| h tl IH]; simpl; [reflexivity | exact IH].
Qed.

Record SagaStep (E S : Type) : Type := mkSagaStep {
  ss_act : S -> StageResult E S;
  ss_undo : S -> S;
  ss_retraction : forall s s', ss_act s = SROk s' -> ss_undo s' = s;
}.

Arguments ss_act {E S} _ _.
Arguments ss_undo {E S} _ _.
Arguments ss_retraction {E S} _ _ _ _.

Fixpoint apply_undos {S : Type} (undos : list (S -> S)) (s : S) : S :=
  match undos with
  | [] => s
  | u :: rest => apply_undos rest (u s)
  end.

Fixpoint run_saga {E S : Type} (steps : list (SagaStep E S)) (s : S) (undos : list (S -> S))
  : StageResult E S * S :=
  match steps with
  | [] => (SROk s, s)
  | st :: rest =>
    match ss_act st s with
    | SROk s' => run_saga rest s' (ss_undo st :: undos)
    | SRRefused e => (SRRefused e, apply_undos undos s)
    end
  end.

Lemma run_saga_refusal_restores {E S : Type} :
  forall (steps : list (SagaStep E S)) (s s0 : S) (undos : list (S -> S)),
    apply_undos undos s = s0 ->
    forall e, fst (run_saga steps s undos) = SRRefused e ->
    snd (run_saga steps s undos) = s0.
Proof.
  induction steps as [| st rest IH]; intros s s0 undos Hinv e Href; simpl in *.
  - discriminate.
  - destruct (ss_act st s) as [s' | e'] eqn:Hact.
    + eapply IH; [| exact Href].
      simpl. rewrite (ss_retraction st s s' Hact). exact Hinv.
    + simpl. exact Hinv.
Qed.

(** 2. `kleisli_saga.act_then_undo_is_id` *)
Theorem act_then_undo_is_id {E S : Type}
  (st : SagaStep E S) (steps : list (SagaStep E S)) (s0 s1 : S) :
  (ss_act st s0 = SROk s1 -> ss_undo st s1 = s0) /\
  (forall e, fst (run_saga steps s0 []) = SRRefused e -> snd (run_saga steps s0 []) = s0).
Proof.
  split.
  - exact (ss_retraction st s0 s1).
  - exact (run_saga_refusal_restores steps s0 s0 [] eq_refl).
Qed.
