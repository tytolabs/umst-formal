(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ===================================================================== *)
(*  UMST-Formal: FreeEnergyLandscape.v                                    *)
(*                                                                        *)
(*  Twin of Lean/FreeEnergyLandscape.lean: the category of free-energy    *)
(*  landscapes over one environment. A landscape is its free energy       *)
(*  above the environment's reference, in quanta of k_B T; a morphism     *)
(*  carries work, information (nats) and dissipation with the balance     *)
(*  F_a + W + I = F_b + D, the one inequality dF <= W_in + k_B T I.       *)
(*  Composition adds costs, identities cost nothing, the tensor is        *)
(*  symmetric monoidal; categories of matter are predicates and dual      *)
(*  pairs are related by the opposite morphism. Zero Axiom / Admitted.    *)
(* ===================================================================== *)

From Stdlib Require Import Arith Lia Reals Lra Eqdep_dec.
Require Import UMSTFormal.Process UMSTFormal.OneInequalitySecondLaw.

(** The environment: the heat bath and the reference potential. *)
Record Environment : Type := mkEnvironment {
  envBath : HeatBath;
  envReference : nat
}.

(** A free-energy landscape: its free energy above the reference, in quanta of k_B T. *)
Record Landscape : Type := mkLandscape { free : nat }.

(** An admissible morphism a -> b: the balance F_a + W + I = F_b + D. *)
Record Hom (a b : Landscape) : Type := mkHom {
  work : nat;
  info : nat;
  dissipation : nat;
  balance : (free a + work + info = free b + dissipation)%nat
}.

Arguments mkHom {a b}.
Arguments work {a b}.
Arguments info {a b}.
Arguments dissipation {a b}.
Arguments balance {a b}.

(** Two morphisms with the same cost are equal (the balance is a proposition on nat). *)
Lemma hom_ext {a b} (f g : Hom a b) :
  work f = work g -> info f = info g -> dissipation f = dissipation g -> f = g.
Proof.
  destruct f as [w i d p], g as [w' i' d' p']; simpl; intros -> -> ->.
  f_equal. apply UIP_dec. exact Nat.eq_dec.
Qed.

(** The one-inequality step of a morphism at the environment's bath. *)
Definition toStep (E : Environment) {a b} (h : Hom a b) : Step :=
  mkStep (envBath E) (kB * bathTemp (envBath E) * (INR (free b) - INR (free a)))
    (kB * bathTemp (envBath E) * INR (work h)) (INR (info h)).

(** Every morphism is an instance of the one inequality of the SecondLaw predicate. *)
Theorem hom_oneInequality (E : Environment) {a b} (h : Hom a b) : oneInequality (toStep E h).
Proof.
  unfold oneInequality, toStep; simpl.
  pose proof kB_pos as hk. pose proof (bathTemp_pos (envBath E)) as hT.
  assert (hkT : 0 < kB * bathTemp (envBath E)) by (apply Rmult_lt_0_compat; assumption).
  pose proof (balance h) as hb. apply (f_equal INR) in hb. rewrite !plus_INR in hb.
  pose proof (pos_INR (dissipation h)) as hd.
  assert (he : INR (free b) - INR (free a) = INR (work h) + INR (info h) - INR (dissipation h)) by lra.
  rewrite he. assert (0 <= kB * bathTemp (envBath E) * INR (dissipation h)) by (apply Rmult_le_pos; lra).
  nra.
Qed.

(** A morphism of given work and information exists exactly when the free energy rises by at most W + I. *)
Theorem admissible_iff (a b : Landscape) (w i : nat) :
  (exists h : Hom a b, work h = w /\ info h = i) <-> (free b <= free a + w + i)%nat.
Proof.
  split.
  - intros [h [<- <-]]. pose proof (balance h). lia.
  - intro hle. assert (p : (free a + w + i = free b + (free a + w + i - free b))%nat) by lia.
    exists (mkHom w i _ p). split; reflexivity.
Qed.

(** A morphism that raises the free energy with no work and no information is refused. *)
Theorem hom_uphill_refused (a : Landscape) (n : nat) (h : Hom a (mkLandscape (free a + 1 + n))) :
  work h = 0%nat -> info h = 0%nat -> False.
Proof. intros hw hi. pose proof (balance h) as hb. simpl in hb. rewrite hw, hi in hb. lia. Qed.

(** The identity: no work, no information, no dissipation. *)
Definition idHom (a : Landscape) : Hom a a := mkHom 0 0 0 (Nat.add_0_r (free a + 0)).

(** Composition (the chaining lemma): costs add. *)
Definition compose {a b c} (f : Hom a b) (g : Hom b c) : Hom a c.
Proof.
  refine (mkHom (work f + work g) (info f + info g) (dissipation f + dissipation g) _).
  pose proof (balance f). pose proof (balance g). lia.
Defined.

(** Left identity of composition. *)
Theorem comp_id_left {a b} (f : Hom a b) : compose (idHom a) f = f.
Proof. apply hom_ext; reflexivity. Qed.

(** Right identity of composition. *)
Theorem comp_id_right {a b} (f : Hom a b) : compose f (idHom b) = f.
Proof. apply hom_ext; simpl; lia. Qed.

(** Associativity of composition. *)
Theorem comp_assoc {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d) :
  compose (compose f g) h = compose f (compose g h).
Proof. apply hom_ext; simpl; lia. Qed.

(** The tensor of landscapes: side by side, free energies add. *)
Definition tensor (a b : Landscape) : Landscape := mkLandscape (free a + free b).

(** The trivial system, unit of the tensor. *)
Definition unit : Landscape := mkLandscape 0.

(** The tensor of morphisms: costs add; admissible morphisms are closed under the tensor. *)
Definition tensorHom {a b a' b'} (f : Hom a b) (g : Hom a' b') : Hom (tensor a a') (tensor b b').
Proof.
  refine (mkHom (work f + work g) (info f + info g) (dissipation f + dissipation g) _).
  pose proof (balance f). pose proof (balance g). simpl. lia.
Defined.

(** The trivial system is a left unit of the tensor. *)
Theorem tensor_unit_left (a : Landscape) : tensor unit a = a.
Proof. destruct a; reflexivity. Qed.

(** The trivial system is a right unit of the tensor. *)
Theorem tensor_unit_right (a : Landscape) : tensor a unit = a.
Proof. destruct a as [x]; unfold tensor, unit; simpl; f_equal; lia. Qed.

(** The tensor is associative. *)
Theorem tensor_assoc (a b c : Landscape) : tensor (tensor a b) c = tensor a (tensor b c).
Proof. unfold tensor; simpl; f_equal; lia. Qed.

(** The tensor is symmetric. *)
Theorem tensor_symm (a b : Landscape) : tensor a b = tensor b a.
Proof. unfold tensor; f_equal; lia. Qed.

(** A store: a morphism that releases free energy with no work and no information. *)
Definition isStore {a b} (h : Hom a b) : Prop := work h = 0%nat /\ info h = 0%nat /\ (free b < free a)%nat.

(** A trigger: a morphism that raises the free energy, paid by work or information. *)
Definition isTrigger {a b} (_ : Hom a b) : Prop := (free a < free b)%nat.

(** An engine: a cycle (equal free energies) driven by information. *)
Definition isEngine {a b} (h : Hom a b) : Prop := free a = free b /\ (0 < info h)%nat.

(** A heat pump: a cycle (equal free energies) driven by work. *)
Definition isHeatPump {a b} (h : Hom a b) : Prop := free a = free b /\ (0 < work h)%nat.

(** A catalyst c: a morphism on c (x) x that is the tensor of the identity on c with a morphism on x. *)
Definition isCatalyst (c : Landscape) {x y} (h : Hom (tensor c x) (tensor c y)) : Prop :=
  exists m : Hom x y, h = tensorHom (idHom c) m.

(** Dual pair (store and trigger, the opposite morphism): the way back up pays the released free energy. *)
Theorem store_trigger_dual {a b} (g : Hom b a) :
  (free b + work g + info g = free a + dissipation g)%nat.
Proof. exact (balance g). Qed.

(** Hysteresis: around a closed loop the input is dissipated exactly, W + I = D. *)
Theorem loop_dissipates_input {a b} (f : Hom a b) (g : Hom b a) :
  (work (compose f g) + info (compose f g) = dissipation (compose f g))%nat.
Proof. pose proof (balance (compose f g)). lia. Qed.

(** A positive semidefinite two-form [[a, c], [c, b]] on naturals: 2 c x y <= a x^2 + b y^2 at every (x, y). *)
Definition PSD (a b c : nat) : Prop := forall x y : nat, (x * (y * (c + c)) <= a * (x * x) + b * (y * y))%nat.

(** Transducer bound (S11): a positive semidefinite two-form bounds its cross coefficient, c^2 <= a b. *)
Theorem transducer_bound (a b c : nat) : PSD a b c -> (c * c <= a * b)%nat.
Proof.
  intro h. destruct a as [| a'].
  - destruct c as [| c'].
    + simpl. lia.
    + exfalso. specialize (h (S b) 1%nat). simpl in h. nia.
  - specialize (h c (S a')).
    assert (hx : (c * (S a' * (c + c)) = S a' * (c * c) + S a' * (c * c))%nat) by ring.
    assert (hy : (b * (S a' * S a') = S a' * (S a' * b))%nat) by ring.
    rewrite hx, hy in h.
    assert (h2 : (S a' * (c * c) <= S a' * (S a' * b))%nat) by lia.
    apply (Nat.mul_le_mono_pos_l _ _ (S a')); [lia | exact h2].
Qed.

(** Propagation (S13): a release front turning a (x) c into b (x) c' with no external work or information advances
    admissibly exactly when the trigger cost c' - c is met by the released exergy a - b. *)
Theorem propagation_iff (a b c c' : Landscape) :
  (exists h : Hom (tensor a c) (tensor b c'), work h = 0%nat /\ info h = 0%nat) <->
  (free c' + free b <= free a + free c)%nat.
Proof.
  rewrite admissible_iff. unfold tensor. simpl. lia.
Qed.
