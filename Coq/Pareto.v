(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ======================================================================== *)
(*  UMSTFormal.Pareto (SEL-L2-PARETO-LEAN) — twin of Lean/Pareto.lean.      *)
(*  Exact Pareto dominance, antichain, completeness, permutation            *)
(*  invariance, and lexicographic winner membership over Q * Q.             *)
(*                                                                          *)
(*  Zero Axiom, Parameter or Admitted.                                      *)
(* ======================================================================== *)

From Stdlib Require Import QArith Lqa List Bool Permutation Lia.
Import ListNotations.
Open Scope Q_scope.

Definition Obj2 : Type := Q * Q.

Definition pareto_dom (a b : Obj2) : Prop :=
  fst a <= fst b /\ snd a <= snd b /\ (fst a < fst b \/ snd a < snd b).

Definition qle_b (x y : Q) : bool :=
  if Qlt_le_dec y x then false else true.

Definition qlt_b (x y : Q) : bool :=
  if Qlt_le_dec x y then true else false.

Lemma qle_b_true (x y : Q) : qle_b x y = true <-> x <= y.
Proof.
  unfold qle_b. destruct (Qlt_le_dec y x); split; intro H; try lra; try discriminate; reflexivity.
Qed.

Lemma qlt_b_true (x y : Q) : qlt_b x y = true <-> x < y.
Proof.
  unfold qlt_b. destruct (Qlt_le_dec x y); split; intro H; try lra; try discriminate; reflexivity.
Qed.

Definition pareto_dom_bool (a b : Obj2) : bool :=
  andb (qle_b (fst a) (fst b))
       (andb (qle_b (snd a) (snd b))
             (orb (qlt_b (fst a) (fst b)) (qlt_b (snd a) (snd b)))).

Lemma pareto_dom_bool_true (a b : Obj2) :
    pareto_dom_bool a b = true <-> pareto_dom a b.
Proof.
  unfold pareto_dom_bool, pareto_dom.
  rewrite !andb_true_iff, orb_true_iff, !qle_b_true, !qlt_b_true.
  tauto.
Qed.

Definition pareto_front (xs : list Obj2) : list Obj2 :=
  filter (fun x => negb (existsb (fun y => pareto_dom_bool y x) xs)) xs.

Lemma mem_pareto_front_iff (xs : list Obj2) (x : Obj2) :
    In x (pareto_front xs) <-> In x xs /\ (forall y, In y xs -> ~ pareto_dom y x).
Proof.
  unfold pareto_front.
  rewrite filter_In, negb_true_iff.
  split; intros [Hx Hnd]; split; try exact Hx.
  - intros y Hy Hdom.
    assert (Hex : existsb (fun z => pareto_dom_bool z x) xs = true).
    { apply existsb_exists. exists y. split; [exact Hy | apply pareto_dom_bool_true; exact Hdom]. }
    rewrite Hex in Hnd. discriminate.
  - destruct (existsb (fun z => pareto_dom_bool z x) xs) eqn:Hex; [| reflexivity].
    apply existsb_exists in Hex. destruct Hex as [y [Hy Hyb]].
    apply pareto_dom_bool_true in Hyb.
    exfalso. exact (Hnd y Hy Hyb).
Qed.

Theorem pareto_dom_irrefl_trans :
    (forall a : Obj2, ~ pareto_dom a a) /\
    (forall a b c : Obj2, pareto_dom a b -> pareto_dom b c -> pareto_dom a c).
Proof.
  split.
  - intros [a1 a2] [_ [_ [H1 | H2]]]; simpl in *; lra.
  - intros [a1 a2] [b1 b2] [c1 c2] [H1 [H2 H3]] [H4 [H5 H6]].
    unfold pareto_dom in *; simpl in *.
    split; [lra |]. split; [lra |].
    destruct H3 as [Hlt | Hlt]; [left | right]; lra.
Qed.

Theorem pareto_front_antichain (xs : list Obj2) (a b : Obj2)
    (ha : In a (pareto_front xs)) (hb : In b (pareto_front xs)) :
    ~ pareto_dom a b.
Proof.
  apply mem_pareto_front_iff in ha.
  apply mem_pareto_front_iff in hb.
  exact (proj2 hb a (proj1 ha)).
Qed.

Lemma filter_length_strict_sub (xs : list Obj2) (x y : Obj2)
    (hy : In y xs) (hyx : pareto_dom y x) :
    (length (filter (fun z => pareto_dom_bool z y) xs) <
     length (filter (fun z => pareto_dom_bool z x) xs))%nat.
Proof.
  induction xs as [| a tl IH].
  - inversion hy.
  - simpl. destruct hy as [-> | Htl].
    + destruct (pareto_dom_bool y y) eqn:Hyy.
      * apply pareto_dom_bool_true in Hyy.
        exfalso. exact (proj1 pareto_dom_irrefl_trans y Hyy).
      * assert (HyxB : pareto_dom_bool y x = true) by (apply pareto_dom_bool_true; exact hyx).
        rewrite HyxB. simpl.
        assert (Hle : (length (filter (fun z => pareto_dom_bool z y) tl) <=
                       length (filter (fun z => pareto_dom_bool z x) tl))%nat).
        { clear IH. induction tl as [| b r IHr]; simpl; [lia |].
          destruct (pareto_dom_bool b y) eqn:Hby.
          - apply pareto_dom_bool_true in Hby.
            assert (Hbx : pareto_dom_bool b x = true).
            { apply pareto_dom_bool_true. exact (proj2 pareto_dom_irrefl_trans b y x Hby hyx). }
            rewrite Hbx. simpl. lia.
          - destruct (pareto_dom_bool b x); simpl; lia. }
        lia.
    + specialize (IH Htl).
      destruct (pareto_dom_bool a y) eqn:Hay.
      * apply pareto_dom_bool_true in Hay.
        assert (Hax : pareto_dom_bool a x = true).
        { apply pareto_dom_bool_true. exact (proj2 pareto_dom_irrefl_trans a y x Hay hyx). }
        rewrite Hax. simpl. lia.
      * destruct (pareto_dom_bool a x); simpl; lia.
Qed.

Lemma pareto_front_complete_aux :
    forall (k : nat) (xs : list Obj2) (x : Obj2),
      In x xs ->
      (length (filter (fun z => pareto_dom_bool z x) xs) <= k)%nat ->
      In x (pareto_front xs) \/ exists y, In y (pareto_front xs) /\ pareto_dom y x.
Proof.
  induction k as [| k IH]; intros xs x hx hlen.
  - left. apply mem_pareto_front_iff. split; [exact hx |].
    intros y hy hdom.
    assert (Hin : In y (filter (fun z => pareto_dom_bool z x) xs)).
    { apply filter_In. split; [exact hy | apply pareto_dom_bool_true; exact hdom]. }
    destruct (filter (fun z => pareto_dom_bool z x) xs) eqn:Hf; simpl in *; [inversion Hin | lia].
  - destruct (existsb (fun y => pareto_dom_bool y x) xs) eqn:Hex.
    + apply existsb_exists in Hex. destruct Hex as [y [hy hyb]].
      apply pareto_dom_bool_true in hyb.
      pose proof (filter_length_strict_sub xs x y hy hyb) as Hlt.
      destruct (IH xs y hy ltac:(lia)) as [HyF | [z [HzF Hzy]]].
      * right. exists y. split; assumption.
      * right. exists z. split; [exact HzF | exact (proj2 pareto_dom_irrefl_trans z y x Hzy hyb)].
    + left. apply mem_pareto_front_iff. split; [exact hx |].
      intros y hy hdom.
      assert (Hex' : existsb (fun z => pareto_dom_bool z x) xs = true).
      { apply existsb_exists. exists y. split; [exact hy | apply pareto_dom_bool_true; exact hdom]. }
      rewrite Hex' in Hex. discriminate.
Qed.

Theorem pareto_front_complete (xs : list Obj2) (x : Obj2) (hx : In x xs) :
    In x (pareto_front xs) \/ exists y, In y (pareto_front xs) /\ pareto_dom y x.
Proof.
  apply (pareto_front_complete_aux (length (filter (fun z => pareto_dom_bool z x) xs)) xs x hx).
  lia.
Qed.

Theorem pareto_front_perm (xs ys : list Obj2) (hPerm : Permutation xs ys) (x : Obj2) :
    In x (pareto_front xs) <-> In x (pareto_front ys).
Proof.
  rewrite !mem_pareto_front_iff.
  split; intros [Hx Hnd]; split.
  - exact (Permutation_in x hPerm Hx).
  - intros y hy. apply Hnd. exact (Permutation_in y (Permutation_sym hPerm) hy).
  - exact (Permutation_in x (Permutation_sym hPerm) Hx).
  - intros y hy. apply Hnd. exact (Permutation_in y hPerm hy).
Qed.

Definition lex_le (a b : Obj2) : Prop :=
  fst a < fst b \/ (fst a == fst b /\ snd a <= snd b).

Theorem lex_winner_mem_pareto_front (xs : list Obj2) (w : Obj2)
    (hw : In w xs) (hMin : forall y, In y xs -> lex_le w y) :
    In w (pareto_front xs).
Proof.
  apply mem_pareto_front_iff. split; [exact hw |].
  intros y hy [Hy1 [Hy2 Hst]].
  destruct (hMin y hy) as [Hlt | [Heq Hle]].
  - lra.
  - destruct Hst; lra.
Qed.
