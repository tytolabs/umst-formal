(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ===================================================================== *)
(*  UMST-Formal: OwnershipFlow.v                                          *)
(*                                                                        *)
(*  Twin of Lean/OwnershipFlow.lean: the ownership order of design        *)
(*  instances (bg below one atom fg c per owner, conflict on top), its    *)
(*  join laws, monotonicity of a dependency closure, the assignment       *)
(*  record update, and noninterference of a first-order labelled          *)
(*  calculus (base values, pairs, projections, a zero test and a strict   *)
(*  let; no lambda abstraction) after Abadi, Banerjee, Heintze and        *)
(*  Riecke, A core calculus of dependency, POPL 1999.                     *)
(*  Zero Axiom, Parameter or Admitted.                                    *)
(* ===================================================================== *)

From Stdlib Require Import PeanoNat Relations.

Inductive Own (C : Type) : Type :=
| bg : Own C
| fg : C -> Own C
| conflict : Own C.

Arguments bg {C}.
Arguments fg {C} _.
Arguments conflict {C}.

Section Lattice.

Context {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).

Definition join (a b : Own C) : Own C :=
  match a, b with
  | bg, b => b
  | fg c, bg => fg c
  | fg c, fg d => if C_eq_dec c d then fg c else conflict
  | fg _, conflict => conflict
  | conflict, _ => conflict
  end.

(* The semilattice order: a <= b when join a b = b. *)
Definition le (a b : Own C) : Prop := join a b = b.

(* own.join_idempotent *)
Theorem join_idempotent : forall a, join a a = a.
Proof.
  intros [| c |]; simpl; try reflexivity.
  destruct (C_eq_dec c c) as [_ | n]; [reflexivity | contradiction n; reflexivity].
Qed.

(* own.join_commutative *)
Theorem join_commutative : forall a b, join a b = join b a.
Proof.
  intros [| c |] [| d |]; simpl; try reflexivity.
  destruct (C_eq_dec c d) as [e | n]; destruct (C_eq_dec d c) as [e' | n'];
    subst; try reflexivity; try (contradiction n; reflexivity); contradiction n'; reflexivity.
Qed.

(* own.join_associative *)
Theorem join_associative : forall a b c, join (join a b) c = join a (join b c).
Proof.
  intros [| x |] [| y |] [| z |]; simpl; try reflexivity;
    repeat (match goal with
            | |- context [C_eq_dec ?p ?q] => destruct (C_eq_dec p q); subst; simpl
            end); try reflexivity; try contradiction.
Qed.

(* own.bg_unit *)
Theorem bg_unit : forall a, join bg a = a /\ join a bg = a.
Proof. intros [| c |]; split; reflexivity. Qed.

(* own.cross_owner_join_top *)
Theorem cross_owner_join_top : forall c d, c <> d -> join (fg c) (fg d) = conflict.
Proof.
  intros c d h; simpl. destruct (C_eq_dec c d) as [e | _]; [contradiction | reflexivity].
Qed.

Lemma le_refl : forall a, le a a.
Proof. exact join_idempotent. Qed.

Lemma le_trans : forall a b c, le a b -> le b c -> le a c.
Proof.
  unfold le; intros a b c hab hbc.
  rewrite <- hbc at 1. rewrite <- join_associative, hab. exact hbc.
Qed.

Lemma le_antisym : forall a b, le a b -> le b a -> a = b.
Proof.
  unfold le; intros a b hab hba. rewrite <- hab, join_commutative. symmetry. exact hba.
Qed.

Lemma le_join_left : forall a b, le a (join a b).
Proof. unfold le; intros a b. rewrite <- join_associative, join_idempotent. reflexivity. Qed.

Lemma le_join_right : forall a b, le b (join a b).
Proof. intros a b. rewrite join_commutative. apply le_join_left. Qed.

Lemma join_least : forall a b c, le a c -> le b c -> le (join a b) c.
Proof. unfold le; intros a b c hac hbc. rewrite join_associative, hbc. exact hac. Qed.

(* own.join_monotone *)
Theorem join_monotone : forall a a' b b', le a a' -> le b b' -> le (join a b) (join a' b').
Proof.
  intros a a' b b' ha hb. apply join_least.
  - eapply le_trans; [exact ha | apply le_join_left].
  - eapply le_trans; [exact hb | apply le_join_right].
Qed.

Lemma bg_le : forall a, le bg a.
Proof. intros a; reflexivity. Qed.

Lemma fg_le_conflict : forall c, le (fg c) conflict.
Proof. intros c; reflexivity. Qed.

Lemma conflict_not_le_fg : forall c, ~ le conflict (fg c).
Proof. intros c h; unfold le in h; simpl in h; discriminate. Qed.

Lemma fg_le_fg : forall c d, le (fg c) (fg d) -> c = d.
Proof.
  unfold le; intros c d h; simpl in h.
  destruct (C_eq_dec c d) as [e | _]; [exact e | discriminate].
Qed.

Lemma le_bg : forall a, le a bg -> a = bg.
Proof. intros [| c |] h; unfold le in h; simpl in h; try reflexivity; discriminate. Qed.

(* ---------------------------------------------------------------------- *)
(* Dependency closure                                                     *)
(* ---------------------------------------------------------------------- *)

(* own.dep_monotone: every node in the reflexive-transitive closure of a has own <= own a. *)
Theorem dep_monotone : forall (N : Type) (E : relation N) (own : N -> Own C),
  (forall a b, E a b -> le (own b) (own a)) ->
  forall a b, clos_refl_trans N E a b -> le (own b) (own a).
Proof.
  intros N E own hE a b h. induction h as [x y e | x | x y z _ ihxy _ ihyz].
  - apply hE; exact e.
  - apply le_refl.
  - eapply le_trans; [exact ihyz | exact ihxy].
Qed.

Corollary dep_no_cross_owner : forall (N : Type) (E : relation N) (own : N -> Own C),
  (forall a b, E a b -> le (own b) (own a)) ->
  forall a b c d, own a = fg c -> own b = fg d -> d <> c -> clos_refl_trans N E a b -> False.
Proof.
  intros N E own hE a b c d ha hb hdc h.
  pose proof (dep_monotone N E own hE a b h) as hle. rewrite ha, hb in hle.
  exact (hdc (fg_le_fg d c hle)).
Qed.

Corollary dep_bg_closure : forall (N : Type) (E : relation N) (own : N -> Own C),
  (forall a b, E a b -> le (own b) (own a)) ->
  forall a b, own a = bg -> clos_refl_trans N E a b -> own b = bg.
Proof.
  intros N E own hE a b ha h.
  pose proof (dep_monotone N E own hE a b h) as hle. rewrite ha in hle. exact (le_bg _ hle).
Qed.

End Lattice.

(* A witness graph: Background solver 0 and kernel 2, client instance 1 of owner 7. *)
Inductive WitnessEdge : nat -> nat -> Prop :=
| client_on_solver : WitnessEdge 1 0
| client_on_kernel : WitnessEdge 1 2
| solver_on_kernel : WitnessEdge 0 2.

Definition witnessOwn (n : nat) : Own nat := match n with 1 => fg 7 | _ => bg end.

Theorem witness_edges_monotone : forall a b, WitnessEdge a b -> le Nat.eq_dec (witnessOwn b) (witnessOwn a).
Proof. intros a b h; destruct h; reflexivity. Qed.

Theorem witness_solver_closure_bg : forall b, clos_refl_trans nat WitnessEdge 0 b -> witnessOwn b = bg.
Proof.
  intros b h. exact (dep_bg_closure Nat.eq_dec nat WitnessEdge witnessOwn witness_edges_monotone 0 b eq_refl h).
Qed.

(* ---------------------------------------------------------------------- *)
(* Assignment record                                                      *)
(* ---------------------------------------------------------------------- *)

Record Assignment (D H C : Type) : Type := mkAssignment
  { content : D; cls : Own C; holder : H }.

Arguments content {D H C} _.
Arguments cls {D H C} _.
Arguments holder {D H C} _.
Arguments mkAssignment {D H C} _ _ _.

Definition assign {D H C : Type} (r : Assignment D H C) (h : H) : Assignment D H C :=
  mkAssignment (content r) (cls r) h.

(* own.assign_preserves_content_and_class *)
Theorem assign_preserves_content_and_class : forall (D H C : Type) (r : Assignment D H C) (h : H),
  content (assign r h) = content r /\ cls (assign r h) = cls r /\ holder (assign r h) = h.
Proof. intros; repeat split; reflexivity. Qed.

(* ---------------------------------------------------------------------- *)
(* Labelled calculus                                                      *)
(* ---------------------------------------------------------------------- *)

Inductive Val : Type :=
| vnat : nat -> Val
| vpair : Val -> Val -> Val.

Inductive Term : Type :=
| tvar : nat -> Term
| tlit : nat -> Term
| tadd : Term -> Term -> Term
| tpair : Term -> Term -> Term
| tfst : Term -> Term
| tsnd : Term -> Term
| tifz : Term -> Term -> Term -> Term
| tlet : Term -> Term -> Term.

Definition extend {A : Type} (x : A) (f : nat -> A) (n : nat) : A :=
  match n with 0 => x | S m => f m end.

Definition addV (a b : option Val) : option Val :=
  match a, b with Some (vnat m), Some (vnat n) => Some (vnat (m + n)) | _, _ => None end.
Definition pairV (a b : option Val) : option Val :=
  match a, b with Some u, Some v => Some (vpair u v) | _, _ => None end.
Definition fstV (a : option Val) : option Val :=
  match a with Some (vpair u _) => Some u | _ => None end.
Definition sndV (a : option Val) : option Val :=
  match a with Some (vpair _ v) => Some v | _ => None end.
Definition ifzV (c a b : option Val) : option Val :=
  match c with Some (vnat 0) => a | Some (vnat (S _)) => b | _ => None end.

(* Environment-based evaluation; None is the typed refusal of a stuck term. *)
Fixpoint eval (rho : nat -> Val) (t : Term) : option Val :=
  match t with
  | tvar i => Some (rho i)
  | tlit n => Some (vnat n)
  | tadd a b => addV (eval rho a) (eval rho b)
  | tpair a b => pairV (eval rho a) (eval rho b)
  | tfst a => fstV (eval rho a)
  | tsnd a => sndV (eval rho a)
  | tifz c a b => ifzV (eval rho c) (eval rho a) (eval rho b)
  | tlet a b => match eval rho a with Some v => eval (extend v rho) b | None => None end
  end.

Section Calculus.

Context {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).

Notation joinC := (join C_eq_dec).
Notation leC := (le C_eq_dec).

Inductive HasLabel : (nat -> Own C) -> Term -> Own C -> Prop :=
| hl_var : forall G i, HasLabel G (tvar i) (G i)
| hl_lit : forall G n, HasLabel G (tlit n) bg
| hl_add : forall G a b l1 l2, HasLabel G a l1 -> HasLabel G b l2 -> HasLabel G (tadd a b) (joinC l1 l2)
| hl_pair : forall G a b l1 l2, HasLabel G a l1 -> HasLabel G b l2 -> HasLabel G (tpair a b) (joinC l1 l2)
| hl_fst : forall G a l, HasLabel G a l -> HasLabel G (tfst a) l
| hl_snd : forall G a l, HasLabel G a l -> HasLabel G (tsnd a) l
| hl_ifz : forall G c a b l0 l1 l2, HasLabel G c l0 -> HasLabel G a l1 -> HasLabel G b l2 ->
    HasLabel G (tifz c a b) (joinC l0 (joinC l1 l2))
| hl_let : forall G a b l1 l2, HasLabel G a l1 -> HasLabel (extend l1 G) b l2 ->
    HasLabel G (tlet a b) (joinC l1 l2)
| hl_sub : forall G t l l', HasLabel G t l -> leC l l' -> HasLabel G t l'.

Definition Agree (G : nat -> Own C) (l : Own C) (r1 r2 : nat -> Val) : Prop :=
  forall x, leC (G x) l -> r1 x = r2 x.

Lemma agree_mono : forall G l l' r1 r2, Agree G l' r1 r2 -> leC l l' -> Agree G l r1 r2.
Proof. intros G l l' r1 r2 h hl x hx. apply h. eapply le_trans; eassumption. Qed.

(* own.noninterference: induction on the typing derivation. *)
Theorem noninterference : forall G t l, HasLabel G t l ->
  forall r1 r2, Agree G l r1 r2 -> eval r1 t = eval r2 t.
Proof.
  intros G t l h. induction h as
    [G i | G n | G a b l1 l2 _ iha _ ihb | G a b l1 l2 _ iha _ ihb | G a l _ iha | G a l _ iha
    | G c a b l0 l1 l2 _ ihc _ iha _ ihb | G a b l1 l2 _ iha _ ihb | G t l l' _ ih hll'];
    intros r1 r2 hag; simpl.
  - rewrite (hag i (le_refl _ _)). reflexivity.
  - reflexivity.
  - rewrite (iha r1 r2 (agree_mono _ _ _ _ _ hag (le_join_left _ _ _))),
            (ihb r1 r2 (agree_mono _ _ _ _ _ hag (le_join_right _ _ _))). reflexivity.
  - rewrite (iha r1 r2 (agree_mono _ _ _ _ _ hag (le_join_left _ _ _))),
            (ihb r1 r2 (agree_mono _ _ _ _ _ hag (le_join_right _ _ _))). reflexivity.
  - rewrite (iha r1 r2 hag). reflexivity.
  - rewrite (iha r1 r2 hag). reflexivity.
  - rewrite (ihc r1 r2 (agree_mono _ _ _ _ _ hag (le_join_left _ _ _))),
            (iha r1 r2 (agree_mono _ _ _ _ _ hag
               (le_trans _ _ _ _ (le_join_left _ l1 l2) (le_join_right _ l0 _)))),
            (ihb r1 r2 (agree_mono _ _ _ _ _ hag
               (le_trans _ _ _ _ (le_join_right _ l1 l2) (le_join_right _ l0 _)))).
    reflexivity.
  - rewrite (iha r1 r2 (agree_mono _ _ _ _ _ hag (le_join_left _ _ _))).
    destruct (eval r2 a) as [v |]; [| reflexivity].
    apply ihb. intros [| x] hx; simpl; [reflexivity |].
    apply hag. eapply le_trans; [exact hx | apply le_join_right].
  - exact (ih r1 r2 (agree_mono _ _ _ _ _ hag hll')).
Qed.

(* The headline case l = bg. *)
Corollary noninterference_bg : forall G t, HasLabel G t bg ->
  forall r1 r2, (forall x, G x = bg -> r1 x = r2 x) -> eval r1 t = eval r2 t.
Proof.
  intros G t h r1 r2 hag. apply (noninterference G t bg h).
  intros x hx. apply hag. exact (le_bg _ _ hx).
Qed.

End Calculus.
