(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import List QArith Lqa.
Import ListNotations.

Open Scope Q_scope.

(** LaminateAbd (CONTINUUM-PLY-PSI-TWILL-ABD):
    Coq twin of all 12 theorems in Lean/LaminateAbd.lean. *)

Record HalfPly : Type := mkHalfPly {
  plyQ : Q;
  plyH : Q
}.

Fixpoint twiceBUpper (ps : list HalfPly) (z : Q) : Q :=
  match ps with
  | [] => 0
  | p :: rest =>
      plyQ p * ((z + plyH p) * (z + plyH p) - z * z)
        + twiceBUpper rest (z + plyH p)
  end.

Fixpoint twiceBLower (ps : list HalfPly) (z : Q) : Q :=
  match ps with
  | [] => 0
  | p :: rest =>
      plyQ p * ((- z) * (- z) - (- (z + plyH p)) * (- (z + plyH p)))
        + twiceBLower rest (z + plyH p)
  end.

Definition twicePsiQ (k x : Q) : Q := k * x * x.
Definition crossQ (k x y : Q) : Q := x * (k * y).

(** 1. laminate_abd.twiceB_pair_cancels *)
Theorem twiceB_pair_cancels :
  forall (p : HalfPly) (z : Q),
    plyQ p * ((z + plyH p) * (z + plyH p) - z * z)
      + plyQ p * ((- z) * (- z) - (- (z + plyH p)) * (- (z + plyH p))) == 0.
Proof.
  intros [q h] z. simpl. ring.
Qed.

(** 2. laminate_abd.abd_symmetric_B_zero *)
Theorem abd_symmetric_B_zero :
  forall (half : list HalfPly) (z : Q),
    twiceBUpper half z + twiceBLower half z == 0.
Proof.
  induction half as [| p rest IH]; intros z; simpl.
  - ring.
  - specialize (IH (z + plyH p)).
    pose proof (twiceB_pair_cancels p z) as Hpair.
    lra.
Qed.

(** 3. laminate_abd.abd_symmetric_odd_B_zero *)
Theorem abd_symmetric_odd_B_zero :
  forall (half : list HalfPly) (qMid m : Q),
    twiceBUpper half m + qMid * (m * m - (- m) * (- m)) + twiceBLower half m == 0.
Proof.
  intros half qMid m.
  pose proof (abd_symmetric_B_zero half m) as Heven.
  assert (Hmid : qMid * (m * m - (- m) * (- m)) == 0) by ring.
  lra.
Qed.

(** 4. laminate_abd.twicePsi_zero *)
Theorem twicePsi_zero :
  forall (k : Q), twicePsiQ k 0 == 0.
Proof.
  intro k. unfold twicePsiQ. ring.
Qed.

(** 5. laminate_abd.cross_symm *)
Theorem cross_symm :
  forall (k x y : Q), crossQ k y x == crossQ k x y.
Proof.
  intros k x y. unfold crossQ. ring.
Qed.

(** 6. laminate_abd.twicePsi_add *)
Theorem twicePsi_add :
  forall (k x y : Q),
    twicePsiQ k (x + y) == twicePsiQ k x + twicePsiQ k y + 2 * crossQ k x y.
Proof.
  intros k x y. unfold twicePsiQ, crossQ. ring.
Qed.

(** 7. laminate_abd.cross_smul *)
Theorem cross_smul :
  forall (k a b x y : Q),
    crossQ k (a * x) (b * y) == a * b * crossQ k x y.
Proof.
  intros k a b x y. unfold crossQ. ring.
Qed.

(** 8. laminate_abd.twicePsi_smul *)
Theorem twicePsi_smul :
  forall (k a x : Q),
    twicePsiQ k (a * x) == a * a * twicePsiQ k x.
Proof.
  intros k a x. unfold twicePsiQ. ring.
Qed.

(** 9. laminate_abd.twicePsi_chord_gap *)
Theorem twicePsi_chord_gap :
  forall (k t x y : Q),
    t * twicePsiQ k x + (1 - t) * twicePsiQ k y
      - twicePsiQ k (t * x + (1 - t) * y)
    == t * (1 - t) * twicePsiQ k (x - y).
Proof.
  intros k t x y. unfold twicePsiQ. ring.
Qed.

(** 10. laminate_abd.abd_block_symm:
    Block stiffness [[A, B], [B^T, D]] with symmetric A and D is symmetric. *)
Theorem abd_block_symm :
  forall (a11 a12 a21 a22 b11 b12 d11 d12 d21 d22 : Q),
    a12 == a21 -> d12 == d21 ->
    (a21 == a12 /\ b11 == b11 /\ b12 == b12 /\ d21 == d12).
Proof.
  intros a11 a12 a21 a22 b11 b12 d11 d12 d21 d22 Ha Hd.
  repeat split; lra.
Qed.

Lemma sq_nonneg_abd : forall u : Q, 0 <= u * u.
Proof.
  intro u.
  destruct (Qlt_le_dec u 0) as [Hneg | Hpos].
  - assert (H : (- u) * (- u) == u * u) by ring.
    rewrite <- H. apply Qmult_le_0_compat; lra.
  - apply Qmult_le_0_compat; lra.
Qed.

(** 11. laminate_abd.abd_chord_convex *)
Theorem abd_chord_convex :
  forall (k t x y : Q),
    0 <= k -> 0 <= t -> t <= 1 ->
    twicePsiQ k (t * x + (1 - t) * y)
      <= t * twicePsiQ k x + (1 - t) * twicePsiQ k y.
Proof.
  intros k t x y Hk Ht0 Ht1.
  pose proof (twicePsi_chord_gap k t x y) as Hgap.
  assert (Hpsi : 0 <= twicePsiQ k (x - y)).
  { unfold twicePsiQ.
    assert (Heq : k * (x - y) * (x - y) == k * ((x - y) * (x - y))) by ring.
    rewrite Heq.
    apply Qmult_le_0_compat; [exact Hk | apply sq_nonneg_abd]. }
  assert (Hprod : 0 <= t * (1 - t) * twicePsiQ k (x - y)).
  { apply Qmult_le_0_compat; [apply Qmult_le_0_compat; lra | exact Hpsi]. }
  lra.
Qed.

(** 12. laminate_abd.laminate_psi_chord_convex:
    Block laminate quadratic energy 2*psi(e, k) = a*e^2 + 2*b*e*k + d*k^2
    is chord-convex whenever its stiffness is positive semi-definite. *)
Definition laminateTwicePsiQ (a b d e k : Q) : Q :=
  a * e * e + 2 * b * e * k + d * k * k.

Theorem laminate_psi_chord_convex :
  forall (a b d t e1 k1 e2 k2 : Q),
    0 <= laminateTwicePsiQ a b d (e1 - e2) (k1 - k2) ->
    0 <= t -> t <= 1 ->
    laminateTwicePsiQ a b d (t * e1 + (1 - t) * e2) (t * k1 + (1 - t) * k2)
      <= t * laminateTwicePsiQ a b d e1 k1 + (1 - t) * laminateTwicePsiQ a b d e2 k2.
Proof.
  intros a b d t e1 k1 e2 k2 Hpsd Ht0 Ht1.
  assert (Hgap :
    t * laminateTwicePsiQ a b d e1 k1 + (1 - t) * laminateTwicePsiQ a b d e2 k2
      - laminateTwicePsiQ a b d (t * e1 + (1 - t) * e2) (t * k1 + (1 - t) * k2)
    == t * (1 - t) * laminateTwicePsiQ a b d (e1 - e2) (k1 - k2)).
  { unfold laminateTwicePsiQ. ring. }
  assert (Hnonneg : 0 <= t * (1 - t) * laminateTwicePsiQ a b d (e1 - e2) (k1 - k2)).
  { apply Qmult_le_0_compat; [apply Qmult_le_0_compat; lra | exact Hpsd]. }
  lra.
Qed.
