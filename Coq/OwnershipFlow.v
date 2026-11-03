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
(*  The labelled lambda calculus with a strict let (noninterference_    *)
(*  lambda), the factorisation x = x'(p), zero information of a          *)
(*  Background output and its SecondLaw consequence, the lattice of      *)
(*  grades and the least labelling of a dependency relation follow.      *)
(*  Zero Axiom, Parameter or Admitted; the real-number lemmas use the    *)
(*  axioms of the standard library's Reals.                              *)
(* ===================================================================== *)

From Stdlib Require Import PeanoNat Relations Reals Lra Lia List.
Require Import UMSTFormal.Process UMSTFormal.ConditionalInformation.

Local Open Scope nat_scope.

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

(* own.order_chain: bg <= fg c <= conflict, and conflict lies below no atom. *)
Theorem order_chain : forall c, le bg (fg c) /\ le (fg c) conflict /\ ~ le conflict (fg c).
Proof. intro c. split; [reflexivity | split; [reflexivity | apply conflict_not_le_fg]]. Qed.

(* own.trust_algebra: the join is associative and conflict absorbs it, the laws of the trust algebra of
   Lean/Crypto/Composability.lean. *)
Theorem own_trust_algebra : forall a b c,
  join (join a b) c = join a (join b c) /\ (forall t, join t conflict = conflict).
Proof. intros a b c. split; [apply join_associative | intros [| x |]; reflexivity]. Qed.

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

(* ---------------------------------------------------------------------- *)
(* Labelled lambda calculus                                               *)
(*                                                                        *)
(* Shapes carry labels: ty_arr s1 la s2 lr names the label la its         *)
(* argument may carry and the latent label lr of its result. Terms are    *)
(* intrinsically shaped over a context of labelled entries; evaluation is *)
(* a total denotational semantics; noninterference is the fundamental     *)
(* lemma of a logical relation, by induction on the labelling derivation. *)
(* ---------------------------------------------------------------------- *)

Local Open Scope list_scope.

Section Lambda.

Context {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).

Notation joinC := (join C_eq_dec).
Notation leC := (le C_eq_dec).

Inductive Ty : Type :=
| ty_nat : Ty
| ty_prod : Ty -> Ty -> Ty
| ty_arr : Ty -> Own C -> Ty -> Own C -> Ty.

Fixpoint denote (s : Ty) : Type :=
  match s with
  | ty_nat => nat
  | ty_prod a b => (denote a * denote b)%type
  | ty_arr a _ b _ => denote a -> denote b
  end.

Definition Entry : Type := (Ty * Own C)%type.

Inductive Var : list Entry -> Entry -> Type :=
| v_here : forall G e, Var (e :: G) e
| v_there : forall G e e', Var G e -> Var (e' :: G) e.

Inductive Tm : list Entry -> Ty -> Type :=
| m_var : forall G s l, Var G (s, l) -> Tm G s
| m_lit : forall G, nat -> Tm G ty_nat
| m_add : forall G, Tm G ty_nat -> Tm G ty_nat -> Tm G ty_nat
| m_pair : forall G s1 s2, Tm G s1 -> Tm G s2 -> Tm G (ty_prod s1 s2)
| m_fst : forall G s1 s2, Tm G (ty_prod s1 s2) -> Tm G s1
| m_snd : forall G s1 s2, Tm G (ty_prod s1 s2) -> Tm G s2
| m_ifz : forall G s, Tm G ty_nat -> Tm G s -> Tm G s -> Tm G s
| m_lam : forall G s1 la s2 lr, Tm ((s1, la) :: G) s2 -> Tm G (ty_arr s1 la s2 lr)
| m_app : forall G s1 la s2 lr, Tm G (ty_arr s1 la s2 lr) -> Tm G s1 -> Tm G s2
| m_let : forall G s1 l s2, Tm G s1 -> Tm ((s1, l) :: G) s2 -> Tm G s2.

Fixpoint Env (G : list Entry) : Type :=
  match G with
  | nil => unit
  | e :: G' => (denote (fst e) * Env G')%type
  end.

Fixpoint lookup {G e} (x : Var G e) : Env G -> denote (fst e) :=
  match x in Var G e return Env G -> denote (fst e) with
  | v_here _ _ => fun r => fst r
  | v_there _ _ _ x' => fun r => lookup x' (snd r)
  end.

Definition ifzN {A : Type} (n : nat) (a b : A) : A := match n with 0 => a | S _ => b end.

Fixpoint leval {G s} (t : Tm G s) : Env G -> denote s :=
  match t in Tm G s return Env G -> denote s with
  | m_var _ _ _ x => fun r => lookup x r
  | m_lit _ n => fun _ => n
  | m_add _ a b => fun r => leval a r + leval b r
  | m_pair _ _ _ a b => fun r => (leval a r, leval b r)
  | m_fst _ _ _ a => fun r => fst (leval a r)
  | m_snd _ _ _ a => fun r => snd (leval a r)
  | m_ifz _ _ c a b => fun r => ifzN (leval c r) (leval a r) (leval b r)
  | m_lam _ _ _ _ _ b => fun r => fun v => leval b (v, r)
  | m_app _ _ _ _ _ f x => fun r => leval f r (leval x r)
  | m_let _ _ _ _ a b => fun r => leval b (leval a r, r)
  end.

Inductive Lab : forall G s, Tm G s -> Own C -> Prop :=
| lb_var : forall G s l (x : Var G (s, l)), Lab G s (m_var G s l x) l
| lb_lit : forall G n, Lab G ty_nat (m_lit G n) bg
| lb_add : forall G a b l1 l2, Lab G ty_nat a l1 -> Lab G ty_nat b l2 ->
    Lab G ty_nat (m_add G a b) (joinC l1 l2)
| lb_pair : forall G s1 s2 a b l1 l2, Lab G s1 a l1 -> Lab G s2 b l2 ->
    Lab G (ty_prod s1 s2) (m_pair G s1 s2 a b) (joinC l1 l2)
| lb_fst : forall G s1 s2 a l, Lab G (ty_prod s1 s2) a l -> Lab G s1 (m_fst G s1 s2 a) l
| lb_snd : forall G s1 s2 a l, Lab G (ty_prod s1 s2) a l -> Lab G s2 (m_snd G s1 s2 a) l
| lb_ifz : forall G s c a b l0 l1 l2, Lab G ty_nat c l0 -> Lab G s a l1 -> Lab G s b l2 ->
    Lab G s (m_ifz G s c a b) (joinC l0 (joinC l1 l2))
| lb_lam : forall G s1 la s2 lr b, Lab ((s1, la) :: G) s2 b lr ->
    Lab G (ty_arr s1 la s2 lr) (m_lam G s1 la s2 lr b) bg
| lb_app : forall G s1 la s2 lr f x lf lx, Lab G (ty_arr s1 la s2 lr) f lf -> Lab G s1 x lx -> leC lx la ->
    Lab G s2 (m_app G s1 la s2 lr f x) (joinC lr lf)
| lb_let : forall G s1 l s2 a b l2, Lab G s1 a l -> Lab ((s1, l) :: G) s2 b l2 ->
    Lab G s2 (m_let G s1 l s2 a b) (joinC l l2)
| lb_sub : forall G s t l l', Lab G s t l -> leC l l' -> Lab G s t l'.

Fixpoint VRel (o : Own C) (s : Ty) : denote s -> denote s -> Prop :=
  match s return denote s -> denote s -> Prop with
  | ty_nat => fun a b => a = b
  | ty_prod s1 s2 => fun a b => VRel o s1 (fst a) (fst b) /\ VRel o s2 (snd a) (snd b)
  | ty_arr s1 la s2 lr => fun f g =>
      forall v w, (leC la o -> VRel o s1 v w) -> leC lr o -> VRel o s2 (f v) (g w)
  end.

Definition LRel (o : Own C) (s : Ty) (l : Own C) (v w : denote s) : Prop := leC l o -> VRel o s v w.

Fixpoint EnvRel (o : Own C) (G : list Entry) : Env G -> Env G -> Prop :=
  match G return Env G -> Env G -> Prop with
  | nil => fun _ _ => True
  | e :: G' => fun r r' => LRel o (fst e) (snd e) (fst r) (fst r') /\ EnvRel o G' (snd r) (snd r')
  end.

Lemma lookup_rel : forall o G e (x : Var G e) r1 r2,
  EnvRel o G r1 r2 -> LRel o (fst e) (snd e) (lookup x r1) (lookup x r2).
Proof.
  intros o G e x. induction x as [G e | G e e' x IH]; intros r1 r2 h; simpl in *.
  - exact (proj1 h).
  - exact (IH _ _ (proj2 h)).
Qed.

(* The fundamental lemma of the logical relation. *)
Theorem fundamental : forall o G s t l, Lab G s t l ->
  forall r1 r2, EnvRel o G r1 r2 -> LRel o s l (leval t r1) (leval t r2).
Proof.
  intros o G s t l h.
  induction h as
    [G s l x | G n | G a b l1 l2 ha iha hb ihb | G s1 s2 a b l1 l2 ha iha hb ihb
    | G s1 s2 a l ha iha | G s1 s2 a l ha iha | G s c a b l0 l1 l2 hc ihc ha iha hb ihb
    | G s1 la s2 lr b hb ihb | G s1 la s2 lr f x lf lx hf ihf hx ihx hlx
    | G s1 l s2 a b l2 ha iha hb ihb | G s t l l' ht iht hll];
    intros r1 r2 hr hl.
  - exact (lookup_rel o _ _ x r1 r2 hr hl).
  - reflexivity.
  - pose proof (iha r1 r2 hr (le_trans C_eq_dec _ _ _ (le_join_left C_eq_dec l1 l2) hl)) as e1.
    pose proof (ihb r1 r2 hr (le_trans C_eq_dec _ _ _ (le_join_right C_eq_dec l1 l2) hl)) as e2.
    simpl in *. rewrite e1, e2. reflexivity.
  - simpl. split.
    + exact (iha r1 r2 hr (le_trans C_eq_dec _ _ _ (le_join_left C_eq_dec l1 l2) hl)).
    + exact (ihb r1 r2 hr (le_trans C_eq_dec _ _ _ (le_join_right C_eq_dec l1 l2) hl)).
  - destruct (iha r1 r2 hr hl) as [h1 _]. exact h1.
  - destruct (iha r1 r2 hr hl) as [_ h2]. exact h2.
  - pose proof (ihc r1 r2 hr (le_trans C_eq_dec _ _ _ (le_join_left C_eq_dec l0 _) hl)) as e0.
    simpl in e0 |- *. rewrite e0. destruct (leval c r2); simpl.
    + apply (iha r1 r2 hr). eapply le_trans; [apply le_join_left |].
      eapply le_trans; [apply le_join_right | exact hl].
    + apply (ihb r1 r2 hr). eapply le_trans; [apply le_join_right |].
      eapply le_trans; [apply le_join_right | exact hl].
  - simpl. intros v w hvw hlr. exact (ihb (v, r1) (w, r2) (conj hvw hr) hlr).
  - simpl.
    refine (ihf r1 r2 hr (le_trans C_eq_dec _ _ _ (le_join_right C_eq_dec lr lf) hl)
              (leval x r1) (leval x r2) _ (le_trans C_eq_dec _ _ _ (le_join_left C_eq_dec lr lf) hl)).
    intro ha. exact (ihx r1 r2 hr (le_trans C_eq_dec _ _ _ hlx ha)).
  - simpl. apply (ihb (leval a r1, r1) (leval a r2, r2) (conj (iha r1 r2 hr) hr)).
    exact (le_trans C_eq_dec _ _ _ (le_join_right C_eq_dec l l2) hl).
  - exact (iht r1 r2 hr (le_trans C_eq_dec _ _ _ hll hl)).
Qed.

Inductive Ground : Ty -> Prop :=
| g_nat : Ground ty_nat
| g_prod : forall a b, Ground a -> Ground b -> Ground (ty_prod a b).

Lemma ground_vrel : forall o s, Ground s -> forall v w : denote s, VRel o s v w <-> v = w.
Proof.
  intros o s g. induction g as [| a b ga iha gb ihb]; intros v w; simpl.
  - split; intro h; exact h.
  - destruct v as [v1 v2], w as [w1 w2]; simpl. split.
    + intros [h1 h2]. apply iha in h1. apply ihb in h2. subst. reflexivity.
    + intro h. inversion h; subst. split; [apply iha | apply ihb]; reflexivity.
Qed.

Fixpoint GroundCtx (G : list Entry) : Prop :=
  match G with nil => True | e :: G' => Ground (fst e) /\ GroundCtx G' end.

Fixpoint LAgree (l : Own C) (G : list Entry) : Env G -> Env G -> Prop :=
  match G return Env G -> Env G -> Prop with
  | nil => fun _ _ => True
  | e :: G' => fun r r' => (leC (snd e) l -> fst r = fst r') /\ LAgree l G' (snd r) (snd r')
  end.

Lemma envRel_of_agree : forall l G, GroundCtx G -> forall r1 r2, LAgree l G r1 r2 -> EnvRel l G r1 r2.
Proof.
  intros l G. induction G as [| e G IH]; intros hg r1 r2 h; simpl in *.
  - exact I.
  - destruct hg as [g hg]. destruct h as [h1 h2]. split.
    + intro hl. apply (proj2 (ground_vrel l (fst e) g _ _)). exact (h1 hl).
    + exact (IH hg _ _ h2).
Qed.

(* own.noninterference: a term of ground shape labelled l, over a context of ground entries, evaluates to equal
   results under two environments that agree on every variable whose label is at most l. *)
Theorem noninterference_lambda : forall G s t l, Lab G s t l -> Ground s -> GroundCtx G ->
  forall r1 r2, LAgree l G r1 r2 -> leval t r1 = leval t r2.
Proof.
  intros G s t l h hs hG r1 r2 hag.
  apply (proj1 (ground_vrel l s hs _ _)).
  exact (fundamental l G s t l h r1 r2 (envRel_of_agree l G hG r1 r2 hag) (le_refl C_eq_dec l)).
Qed.

Corollary noninterference_lambda_bg : forall G s t, Lab G s t bg -> Ground s -> GroundCtx G ->
  forall r1 r2, LAgree bg G r1 r2 -> leval t r1 = leval t r2.
Proof. intros G s t h. exact (noninterference_lambda G s t bg h). Qed.

(* fst (3, \y. h) reads the Foreground variable h inside an unapplied closure and is labelled Background. *)
Lemma witness_unapplied_closure_bg : forall c,
  Lab ((ty_nat, fg c) :: nil) ty_nat
    (m_fst _ _ _ (m_pair _ _ _ (m_lit _ 3)
       (m_lam _ ty_nat bg ty_nat (fg c) (m_var _ ty_nat (fg c) (v_there _ _ _ (v_here _ _)))))) bg.
Proof.
  intro c. eapply lb_sub; [apply lb_fst; apply lb_pair; [apply lb_lit | apply lb_lam; apply lb_var] | reflexivity].
Qed.

(* own.curry_to_background: if the context extended by p at Fg c labels t at l, the context labels the abstraction
   over p at Bg with argument label Fg c and latent label l, and applying it to a term p labelled at most Fg c is
   labelled l and evaluates to t at the value of p: the curry isomorphism Hom(P x X, A) ~ Hom(X, A^P) as the
   soundness of the factorisation x = x'(p). The lam rule asks nothing of the context, so this holds for every
   context, in particular one whose every variable is Background. *)
Theorem curry_to_background : forall G s1 c s2 l (t : Tm ((s1, fg c) :: G) s2),
  Lab ((s1, fg c) :: G) s2 t l ->
  Lab G (ty_arr s1 (fg c) s2 l) (m_lam G s1 (fg c) s2 l t) bg /\
  forall p lp, Lab G s1 p lp -> leC lp (fg c) ->
    Lab G s2 (m_app G s1 (fg c) s2 l (m_lam G s1 (fg c) s2 l t) p) l /\
    forall r, leval (m_app G s1 (fg c) s2 l (m_lam G s1 (fg c) s2 l t) p) r = leval t (leval p r, r).
Proof.
  intros G s1 c s2 l t h. split; [exact (lb_lam G s1 (fg c) s2 l t h) |].
  intros p lp hp hlp. split.
  - pose proof (lb_app G s1 (fg c) s2 l _ p bg lp (lb_lam G s1 (fg c) s2 l t h) hp hlp) as H.
    rewrite (proj2 (bg_unit C_eq_dec l)) in H. exact H.
  - intro r. reflexivity.
Qed.

(* own.noninterference_zero_information: for a Background-labelled term of ground shape over a ground context and
   environments built from Foreground inputs x and Background inputs y that agree on every Background variable
   whenever y agrees, the output is a readout of the Background inputs alone (by own.noninterference); a readout
   carries I(X; Y2 | Y1) = 0 and a zero measurement-cost bound over the entropies of the history
   (conditionalInformation.readout_conditional_zero, classicalMeasurementCost.zero_info_zero_energy), and with
   independent inputs the information of the output, between 0 and that of the product joint, is 0 with a zero
   bound. *)
Theorem noninterference_zero_information : forall G s t, Lab G s t bg -> Ground s -> GroundCtx G ->
  forall (X Y O : Type) (x0 : X) (env : X -> Y -> Env G) (obs : denote s -> O),
  (forall x x' y, LAgree bg G (env x y) (env x' y)) ->
  (forall x y, obs (leval t (env x y)) = obs (leval t (env x0 y))) /\
  (forall hX hY1 hXY1 hY hXY T,
     (mutualInformation hX hY1 hXY1 <= mutualInformation hX hY hXY)%R ->
     (mutualInformation hX hY hXY <= mutualInformation hX hY1 hXY1)%R ->
     conditionalMutualInformation hXY1 hY hY1 hXY = 0%R /\
     measurementEnergyLowerBound T (conditionalMutualInformation hXY1 hY hY1 hXY) = 0%R) /\
  (forall iOut iProd T, (iOut <= iProd)%R -> iProd = 0%R -> (0 <= iOut)%R ->
     iOut = 0%R /\ measurementEnergyLowerBound T iOut = 0%R).
Proof.
  intros G s t h hs hG X Y O x0 env obs hag. split; [| split].
  - intros x y. f_equal. exact (noninterference_lambda G s t bg h hs hG _ _ (hag x x0 y)).
  - intros hX hY1 hXY1 hY hXY T h1 h2.
    pose proof (readout_conditional_zero hX hY1 hXY1 hY hXY h1 h2) as hz. split; [exact hz |].
    rewrite hz. exact (zero_info_zero_energy T).
  - intros iOut iProd T h1 h2 h3. assert (hz : iOut = 0%R) by lra. split; [exact hz |].
    rewrite hz. exact (zero_info_zero_energy T).
Qed.

(* own.background_feedback_extracts_no_work: a feedback process whose information is that of the output of a
   Background-labelled term about independent Foreground inputs (between 0 and the information 0 of the product
   joint) satisfies the one predicate SecondLaw (measureFeedback f) (feedback I) exactly when W_ext <= -dF. Regime:
   finite distributions, inputs independent, the bath of f. *)
Theorem background_feedback_extracts_no_work : forall G s t, Lab G s t bg -> Ground s -> GroundCtx G ->
  forall (X Y O : Type) (x0 : X) (env : X -> Y -> Env G) (obs : denote s -> O),
  (forall x x' y, LAgree bg G (env x y) (env x' y)) ->
  forall (f : FeedbackProcess) iOut iProd, (iOut <= iProd)%R -> iProd = 0%R -> (0 <= iOut)%R ->
  (forall x y, obs (leval t (env x y)) = obs (leval t (env x0 y))) /\
  (SecondLaw (measureFeedback f) (feedback iOut) <-> (extWork f <= - deltaFreeEnergy f)%R).
Proof.
  intros G s t h hs hG X Y O x0 env obs hag f iOut iProd h1 h2 h3.
  destruct (noninterference_zero_information G s t h hs hG X Y O x0 env obs hag) as [hf [_ hp]].
  destruct (hp iOut iProd 0%R h1 h2 h3) as [hz _]. split; [exact hf |].
  simpl. rewrite hz, Rmult_0_r, Rplus_0_r. tauto.
Qed.

Fixpoint joinOver {N : Type} (f : N -> Own C) (xs : list N) : Own C :=
  match xs with nil => bg | b :: bs => joinC (f b) (joinOver f bs) end.

Lemma joinOver_mem : forall (N : Type) (f : N -> Own C) xs b, In b xs -> leC (f b) (joinOver f xs).
Proof.
  intros N f xs b. induction xs as [| x xs ih]; simpl; [tauto |]. intros [e | e].
  - subst. apply le_join_left.
  - eapply le_trans; [exact (ih e) | apply le_join_right].
Qed.

Lemma joinOver_least : forall (N : Type) (f : N -> Own C) xs u, (forall b, In b xs -> leC (f b) u) ->
  leC (joinOver f xs) u.
Proof.
  intros N f xs u. induction xs as [| x xs ih]; simpl; intro h; [reflexivity |].
  apply join_least; [apply h; left; reflexivity | apply ih; intros b hb; apply h; right; exact hb].
Qed.

(* own.label_inference_least: on a dependency relation E whose closure from each node is the finite list reach a
   and whose out-edges are the finite list succ a, with declared labels base, the labelling
   L a = join over reach a of base satisfies base a <= L a and L b <= L a on every edge, lies below every labelling
   that does, and is the fixed point L a = base a join (join over succ a of L): the least fixed point. *)
Theorem label_inference_least : forall (N : Type) (E : relation N) (base : N -> Own C) (reach succ : N -> list N),
  (forall a b, In b (reach a) <-> clos_refl_trans N E a b) -> (forall a b, In b (succ a) <-> E a b) ->
  (forall a, leC (base a) (joinOver base (reach a))) /\
  (forall a b, E a b -> leC (joinOver base (reach b)) (joinOver base (reach a))) /\
  (forall L : N -> Own C, (forall a, leC (base a) (L a)) -> (forall a b, E a b -> leC (L b) (L a)) ->
     forall a, leC (joinOver base (reach a)) (L a)) /\
  (forall a, joinOver base (reach a) = joinC (base a) (joinOver (fun b => joinOver base (reach b)) (succ a))).
Proof.
  intros N E base reach succ hr hs.
  assert (p1 : forall a, leC (base a) (joinOver base (reach a))).
  { intro a. apply joinOver_mem. apply hr. apply rt_refl. }
  assert (p2 : forall a b, E a b -> leC (joinOver base (reach b)) (joinOver base (reach a))).
  { intros a b e. apply joinOver_least. intros x hx. apply joinOver_mem. apply hr.
    eapply rt_trans; [apply rt_step; exact e | apply hr; exact hx]. }
  split; [exact p1 | split; [exact p2 | split]].
  - intros L hb hE a. apply joinOver_least. intros x hx.
    eapply le_trans; [apply hb | apply (dep_monotone C_eq_dec N E L hE); apply hr; exact hx].
  - intro a. apply (le_antisym C_eq_dec).
    + apply joinOver_least. intros x hx. apply hr in hx. apply clos_rt_rt1n in hx.
      destruct hx as [| y z e hyz].
      * apply le_join_left.
      * eapply le_trans; [apply joinOver_mem; apply hr; apply clos_rt1n_rt; exact hyz |].
        eapply le_trans; [apply (joinOver_mem N (fun b => joinOver base (reach b))); apply hs; exact e |].
        apply le_join_right.
    + apply join_least; [apply p1 |]. apply joinOver_least. intros c hc. apply p2. apply hs. exact hc.
Qed.

End Lambda.

(* ---------------------------------------------------------------------- *)
(* The product of the evidence meet order and the dual ownership order.   *)
(* EvidenceFormMeet.v (the evidence_form.* rows) is not in _CoqProject,  *)
(* so its seven forms, rank and meet are restated here.                   *)
(* ---------------------------------------------------------------------- *)

Inductive EvidenceForm : Type := derived | bounded | measured | cited | policy | definition | absent.

Definition rank (f : EvidenceForm) : nat :=
  match f with absent => 0 | definition => 1 | policy => 2 | cited => 3 | measured => 4 | bounded => 5 | derived => 6 end.

Definition emeet (a b : EvidenceForm) : EvidenceForm := if Nat.leb (rank a) (rank b) then a else b.
Definition ejoin (a b : EvidenceForm) : EvidenceForm := if Nat.leb (rank a) (rank b) then b else a.

Section EvidenceProduct.

Context {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).

Notation joinC := (join C_eq_dec).
Notation leC := (le C_eq_dec).

Definition ownMeet (a b : Own C) : Own C :=
  match a, b with
  | conflict, b => b
  | fg c, conflict => fg c
  | fg c, fg d => if C_eq_dec c d then fg c else bg
  | fg _, bg => bg
  | bg, _ => bg
  end.

Definition gradeLe (x y : EvidenceForm * Own C) : Prop := emeet (fst x) (fst y) = fst x /\ leC (snd y) (snd x).
Definition derive (x y : EvidenceForm * Own C) : EvidenceForm * Own C := (emeet (fst x) (fst y), joinC (snd x) (snd y)).
Definition gradeJoin (x y : EvidenceForm * Own C) : EvidenceForm * Own C := (ejoin (fst x) (fst y), ownMeet (snd x) (snd y)).

Lemma eLe : forall a b, emeet a b = a <-> rank a <= rank b.
Proof. intros a b; destruct a, b; unfold emeet; simpl; split; intro; first [lia | reflexivity | discriminate]. Qed.

Lemma eInj : forall a b, rank a = rank b -> a = b.
Proof. intros a b; destruct a, b; simpl; intro; first [reflexivity | discriminate]. Qed.

Lemma eMeetRank : forall a b, rank (emeet a b) = Nat.min (rank a) (rank b).
Proof. intros a b. unfold emeet. destruct (Nat.leb (rank a) (rank b)) eqn:e; apply Nat.leb_le in e || apply Nat.leb_gt in e; lia. Qed.

Lemma eJoinRank : forall a b, rank (ejoin a b) = Nat.max (rank a) (rank b).
Proof. intros a b. unfold ejoin. destruct (Nat.leb (rank a) (rank b)) eqn:e; apply Nat.leb_le in e || apply Nat.leb_gt in e; lia. Qed.

Lemma fgLe : forall (e : C) (a : Own C), leC (fg e) a -> a = fg e \/ a = conflict.
Proof.
  intros e a h. destruct a as [| c |]; unfold le, join in h.
  - discriminate.
  - left. destruct (C_eq_dec e c) as [ec | ec]; [subst; reflexivity | discriminate].
  - right; reflexivity.
Qed.

Lemma ownMeet_glb : forall a b z : Own C, leC (ownMeet a b) a /\ leC (ownMeet a b) b /\
  (leC z a -> leC z b -> leC z (ownMeet a b)).
Proof.
  intros a b z. split; [| split].
  - destruct a as [| c |], b as [| d |]; unfold le, join, ownMeet; try reflexivity;
      try (destruct (C_eq_dec c d); simpl); try (destruct (C_eq_dec c c) as [|n]; [reflexivity | contradiction n; reflexivity]); reflexivity.
  - destruct a as [| c |], b as [| d |]; unfold le, join, ownMeet; try reflexivity;
      try (destruct (C_eq_dec c d) as [e|]; [subst | ]; simpl); try (destruct (C_eq_dec d d) as [|n]; [reflexivity | contradiction n; reflexivity]); reflexivity.
  - intros ha hb. destruct z as [| e |].
    + reflexivity.
    + destruct (fgLe e a ha) as [-> | ->]; destruct (fgLe e b hb) as [-> | ->]; unfold ownMeet;
        try (destruct (C_eq_dec e e) as [|n]; [| contradiction n; reflexivity]); first [apply le_refl | reflexivity].
    + unfold le, join in ha, hb. subst. reflexivity.
Qed.

(* own.evidence_product_lattice: the product order is a partial order in which derive is the greatest lower bound
   and gradeJoin the least upper bound, so the product is a lattice; derive is monotone and acts by the evidence meet
   on the first coordinate and the ownership join on the second. *)
Theorem evidence_product_lattice :
  (forall x, gradeLe x x) /\
  (forall x y z, gradeLe x y -> gradeLe y z -> gradeLe x z) /\
  (forall x y, gradeLe x y -> gradeLe y x -> x = y) /\
  (forall x y, gradeLe (derive x y) x /\ gradeLe (derive x y) y /\
     forall z, gradeLe z x -> gradeLe z y -> gradeLe z (derive x y)) /\
  (forall x y, gradeLe x (gradeJoin x y) /\ gradeLe y (gradeJoin x y) /\
     forall z, gradeLe x z -> gradeLe y z -> gradeLe (gradeJoin x y) z) /\
  (forall x x' y y', gradeLe x x' -> gradeLe y y' -> gradeLe (derive x y) (derive x' y')) /\
  (forall x y, fst (derive x y) = emeet (fst x) (fst y) /\ snd (derive x y) = joinC (snd x) (snd y)).
Proof.
  assert (refl : forall x, gradeLe x x).
  { intros [e o]. split; [apply eLe; lia | apply le_refl]. }
  assert (trans : forall x y z, gradeLe x y -> gradeLe y z -> gradeLe x z).
  { intros x y z [h1 h2] [h3 h4]. split.
    - apply eLe. apply eLe in h1. apply eLe in h3. lia.
    - eapply le_trans; [exact h4 | exact h2]. }
  assert (glb : forall x y, gradeLe (derive x y) x /\ gradeLe (derive x y) y /\
     forall z, gradeLe z x -> gradeLe z y -> gradeLe z (derive x y)).
  { intros [e1 o1] [e2 o2]. unfold gradeLe, derive; cbn [fst snd]. split; [| split].
    - split; [apply eLe; rewrite eMeetRank; lia | apply le_join_left].
    - split; [apply eLe; rewrite eMeetRank; lia | apply le_join_right].
    - intros [e3 o3] [h1 h2] [h3 h4]; cbn [fst snd] in *. apply eLe in h1. apply eLe in h3. split.
      + apply eLe. rewrite eMeetRank. lia.
      + apply join_least; assumption. }
  split; [exact refl | split; [exact trans | split; [| split; [exact glb | split; [| split]]]]].
  - intros [e1 o1] [e2 o2] [h1 h2] [h3 h4]; cbn [fst snd] in *. apply eLe in h1. apply eLe in h3. f_equal.
    + apply eInj. lia.
    + apply (le_antisym C_eq_dec); assumption.
  - intros [e1 o1] [e2 o2]. unfold gradeLe, gradeJoin; cbn [fst snd].
    destruct (ownMeet_glb o1 o2 o1) as [m1 [m2 _]]. split; [| split].
    + split; [apply eLe; rewrite eJoinRank; lia | exact m1].
    + split; [apply eLe; rewrite eJoinRank; lia | exact m2].
    + intros [e3 o3] [h1 h2] [h3 h4]; cbn [fst snd] in *. apply eLe in h1. apply eLe in h3. split.
      * apply eLe. rewrite eJoinRank. lia.
      * apply (proj2 (proj2 (ownMeet_glb o1 o2 o3))); assumption.
  - intros x x' y y' hx hy. destruct (glb x y) as [g1 [g2 _]]. destruct (glb x' y') as [_ [_ g3]].
    apply g3; [eapply trans; [exact g1 | exact hx] | eapply trans; [exact g2 | exact hy]].
  - intros x y. split; reflexivity.
Qed.

End EvidenceProduct.
