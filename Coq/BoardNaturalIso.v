(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(**
  BoardNaturalIso (FORMAL-BOARD-NATURAL-ISO):
  Exact Coq twin of Lean/BoardNaturalIso.lean, Agda/BoardNaturalIso.agda,
  and Haskell/UMST/BoardNaturalIso.hs.
    1. `natural_iso`
    2. `latest_is_projection`
    3. `decode_encode_id`
    4. `encode_decode_on_image`
    5. `edge_map_commutes`
*)

From Stdlib Require Import List.
Import ListNotations.

Record SchemaInstance (K A : Type) : Type := mkSchemaInstance {
  si_entries : list (K * A);
}.

Arguments mkSchemaInstance {K A} _.
Arguments si_entries {K A} _.

Definition map_entries {K A B : Type} (f : A -> B) (s : SchemaInstance K A) : SchemaInstance K B :=
  mkSchemaInstance (map (fun p => (fst p, f (snd p))) (si_entries s)).

Record BoardView (K A : Type) : Type := mkBoardView { bv_state : SchemaInstance K A }.
Record DevView (K A : Type) : Type := mkDevView { dv_state : SchemaInstance K A }.

Arguments mkBoardView {K A} _.
Arguments bv_state {K A} _.
Arguments mkDevView {K A} _.
Arguments dv_state {K A} _.

Definition to_board {K A : Type} (d : DevView K A) : BoardView K A := mkBoardView (dv_state d).
Definition to_dev {K A : Type} (b : BoardView K A) : DevView K A := mkDevView (bv_state b).

Definition map_board {K A B : Type} (f : A -> B) (b : BoardView K A) : BoardView K B :=
  mkBoardView (map_entries f (bv_state b)).

Definition map_dev {K A B : Type} (f : A -> B) (d : DevView K A) : DevView K B :=
  mkDevView (map_entries f (dv_state d)).

(** 1. `board_natural_iso.natural_iso` *)
Theorem natural_iso {K A B : Type} (f : A -> B) :
  (forall d : DevView K A, to_dev (to_board d) = d) /\
  (forall b : BoardView K A, to_board (to_dev b) = b) /\
  (forall d : DevView K A, to_board (map_dev f d) = map_board f (to_board d)).
Proof.
  split; [| split].
  - intros [s]. reflexivity.
  - intros [s]. reflexivity.
  - intros [s]. reflexivity.
Qed.

(** `latest` projects a history list onto its last element, if any. *)
Fixpoint latest {A : Type} (h : list A) : list A :=
  match h with
  | [] => []
  | [x] => [x]
  | _ :: xs => latest xs
  end.

(** 2. `board_natural_iso.latest_is_projection` *)
Theorem latest_is_projection {A : Type} (h : list A) :
  latest (latest h) = latest h.
Proof.
  induction h as [| x xs IH].
  - reflexivity.
  - destruct xs as [| y ys].
    + reflexivity.
    + simpl in *. exact IH.
Qed.

(** Encoding with a left inverse on a keyed record set. *)
Record LeftInvEncoding (A B : Type) : Type := mkLeftInvEncoding {
  enc_fn   : A -> B;
  dec_fn   : B -> A;
  left_inv : forall x : A, dec_fn (enc_fn x) = x;
}.

Arguments enc_fn {A B} _ _.
Arguments dec_fn {A B} _ _.
Arguments left_inv {A B} _ _.

(** 3. `board_natural_iso.decode_encode_id` *)
Theorem decode_encode_id {A B : Type} (E : LeftInvEncoding A B) (x : A) :
  dec_fn E (enc_fn E x) = x.
Proof. exact (left_inv E x). Qed.

(** 4. `board_natural_iso.encode_decode_on_image` *)
Theorem encode_decode_on_image {A B : Type} (E : LeftInvEncoding A B) (y : B) :
  (exists x : A, enc_fn E x = y) -> enc_fn E (dec_fn E y) = y.
Proof.
  intros [x Hx]. subst y. rewrite (left_inv E x). reflexivity.
Qed.

Definition induced_edge {A B : Type} (E : LeftInvEncoding A B) (edgeA : A -> A) (b : B) : B :=
  enc_fn E (edgeA (dec_fn E b)).

(** 5. `board_natural_iso.edge_map_commutes` *)
Theorem edge_map_commutes {A B : Type} (E : LeftInvEncoding A B) (edgeA : A -> A) (x : A) :
  induced_edge E edgeA (enc_fn E x) = enc_fn E (edgeA x).
Proof.
  unfold induced_edge. rewrite (left_inv E x). reflexivity.
Qed.
