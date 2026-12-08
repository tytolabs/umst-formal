(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ===================================================================== *)
(*  UMST-Formal: UrgeHilbertPersist.v                                     *)
(*                                                                        *)
(*  Twin of Lean/Urge/HilbertPersist.lean: the two-dimensional Hilbert    *)
(*  curve of order n over nat (umst-math d2xy and xy2d), its round trip   *)
(*  in both directions, its locality (consecutive indices name cells at   *)
(*  Manhattan distance 1), the refusal of indices and cells outside the   *)
(*  grid, and the persist key law: the key decodes to its coordinates and *)
(*  two sequence numbers one side apart share a key. Every statement is  *)
(*  proved for every order n by induction. Zero Axiom, Parameter or      *)
(*  Admitted.                                                             *)
(* ===================================================================== *)

From Stdlib Require Import Arith Bool Lia.

(** Side of the order-n grid, 2^n. *)
Fixpoint side (n : nat) : nat :=
  match n with
  | O => 1
  | S m => 2 * side m
  end.

(** Number of cells of the order-n grid, 4^n. *)
Fixpoint cells (n : nat) : nat :=
  match n with
  | O => 1
  | S m => 4 * cells m
  end.

Lemma side_pos : forall n, 0 < side n.
Proof. induction n; simpl; lia. Qed.

Lemma cells_pos : forall n, 0 < cells n.
Proof. induction n; simpl; lia. Qed.

(** Index to cell (umst-math d2xy). *)
Fixpoint d2xy (n d : nat) : nat * nat :=
  match n with
  | O => (0, 0)
  | S m =>
    if d <? cells m then
      (snd (d2xy m d), fst (d2xy m d))
    else if d <? 2 * cells m then
      (fst (d2xy m (d - cells m)), snd (d2xy m (d - cells m)) + side m)
    else if d <? 3 * cells m then
      (fst (d2xy m (d - 2 * cells m)) + side m, snd (d2xy m (d - 2 * cells m)) + side m)
    else
      (side m + (side m - 1 - snd (d2xy m (d - 3 * cells m))), side m - 1 - fst (d2xy m (d - 3 * cells m)))
  end.

(** Cell to index (umst-math xy2d). *)
Fixpoint xy2d (n x y : nat) : nat :=
  match n with
  | O => 0
  | S m =>
    if x <? side m then
      if y <? side m then xy2d m y x
      else cells m + xy2d m x (y - side m)
    else
      if y <? side m then 3 * cells m + xy2d m (side m - 1 - y) (side m - 1 - (x - side m))
      else 2 * cells m + xy2d m (x - side m) (y - side m)
  end.

(** Manhattan distance of two grid cells. *)
Definition manhattan (p q : nat * nat) : nat :=
  (fst p - fst q) + (fst q - fst p) + (snd p - snd q) + (snd q - snd p).

Lemma d2xy_q0 : forall n d, d < cells n ->
  d2xy (S n) d = (snd (d2xy n d), fst (d2xy n d)).
Proof.
  intros n d h. simpl. destruct (Nat.ltb_spec d (cells n)); [reflexivity | lia].
Qed.

Lemma d2xy_q1 : forall n d, cells n <= d -> d < 2 * cells n ->
  d2xy (S n) d = (fst (d2xy n (d - cells n)), snd (d2xy n (d - cells n)) + side n).
Proof.
  intros n d h0 h. cbn [d2xy].
  destruct (Nat.ltb_spec d (cells n)); [lia |].
  destruct (Nat.ltb_spec d (2 * cells n)); [reflexivity | lia].
Qed.

Lemma d2xy_q2 : forall n d, 2 * cells n <= d -> d < 3 * cells n ->
  d2xy (S n) d =
    (fst (d2xy n (d - 2 * cells n)) + side n, snd (d2xy n (d - 2 * cells n)) + side n).
Proof.
  intros n d h0 h. cbn [d2xy].
  destruct (Nat.ltb_spec d (cells n)); [lia |].
  destruct (Nat.ltb_spec d (2 * cells n)); [lia |].
  destruct (Nat.ltb_spec d (3 * cells n)); [reflexivity | lia].
Qed.

Lemma d2xy_q3 : forall n d, 3 * cells n <= d ->
  d2xy (S n) d =
    (side n + (side n - 1 - snd (d2xy n (d - 3 * cells n))), side n - 1 - fst (d2xy n (d - 3 * cells n))).
Proof.
  intros n d h0. cbn [d2xy].
  destruct (Nat.ltb_spec d (cells n)); [lia |].
  destruct (Nat.ltb_spec d (2 * cells n)); [lia |].
  destruct (Nat.ltb_spec d (3 * cells n)); [lia | reflexivity].
Qed.

(** The grid is never empty (hilbert2.grid_pos). *)
Theorem grid_pos : forall n, 0 < side n /\ 0 < cells n.
Proof. intro n. exact (conj (side_pos n) (cells_pos n)). Qed.

(** The quarter equations (hilbert2.quarters). *)
Theorem d2xy_quarters : forall n,
  (forall d, d < cells n -> d2xy (S n) d = (snd (d2xy n d), fst (d2xy n d))) /\
  (forall d, cells n <= d -> d < 2 * cells n ->
     d2xy (S n) d = (fst (d2xy n (d - cells n)), snd (d2xy n (d - cells n)) + side n)) /\
  (forall d, 2 * cells n <= d -> d < 3 * cells n ->
     d2xy (S n) d = (fst (d2xy n (d - 2 * cells n)) + side n, snd (d2xy n (d - 2 * cells n)) + side n)) /\
  (forall d, 3 * cells n <= d ->
     d2xy (S n) d =
       (side n + (side n - 1 - snd (d2xy n (d - 3 * cells n))), side n - 1 - fst (d2xy n (d - 3 * cells n)))).
Proof. intro n. exact (conj (d2xy_q0 n) (conj (d2xy_q1 n) (conj (d2xy_q2 n) (d2xy_q3 n)))). Qed.

(** Every index of the grid lands on a cell of the grid (hilbert2.d2xy_in_grid). *)
Theorem d2xy_lt : forall n d, d < cells n -> fst (d2xy n d) < side n /\ snd (d2xy n d) < side n.
Proof.
  induction n as [| n IH]; intros d h.
  - simpl. lia.
  - change (cells (S n)) with (4 * cells n) in h. change (side (S n)) with (2 * side n).
    destruct (Nat.lt_ge_cases d (cells n)) as [h1 | h1].
    + rewrite (d2xy_q0 n d h1). destruct (IH d h1). cbn [fst snd]. lia.
    + destruct (Nat.lt_ge_cases d (2 * cells n)) as [h2 | h2].
      * rewrite (d2xy_q1 n d h1 h2). destruct (IH (d - cells n) ltac:(lia)). cbn [fst snd]. lia.
      * destruct (Nat.lt_ge_cases d (3 * cells n)) as [h3 | h3].
        -- rewrite (d2xy_q2 n d h2 h3). destruct (IH (d - 2 * cells n) ltac:(lia)). cbn [fst snd]. lia.
        -- rewrite (d2xy_q3 n d h3). destruct (IH (d - 3 * cells n) ltac:(lia)). cbn [fst snd]. lia.
Qed.

(** Every cell of the grid has an index of the grid (hilbert2.xy2d_in_range). *)
Theorem xy2d_lt : forall n x y, x < side n -> y < side n -> xy2d n x y < cells n.
Proof.
  induction n as [| n IH]; intros x y hx hy.
  - simpl. lia.
  - change (side (S n)) with (2 * side n) in hx, hy. change (cells (S n)) with (4 * cells n).
    cbn [xy2d].
    destruct (Nat.ltb_spec x (side n)); destruct (Nat.ltb_spec y (side n)).
    + specialize (IH y x ltac:(lia) ltac:(lia)). lia.
    + specialize (IH x (y - side n) ltac:(lia) ltac:(lia)). lia.
    + specialize (IH (side n - 1 - y) (side n - 1 - (x - side n)) ltac:(lia) ltac:(lia)). lia.
    + specialize (IH (x - side n) (y - side n) ltac:(lia) ltac:(lia)). lia.
Qed.

(** Round trip, cell side (hilbert2.round_trip_cell). *)
Theorem d2xy_xy2d : forall n x y, x < side n -> y < side n -> d2xy n (xy2d n x y) = (x, y).
Proof.
  induction n as [| n IH]; intros x y hx hy.
  - simpl in *. f_equal; lia.
  - change (side (S n)) with (2 * side n) in hx, hy.
    cbn [xy2d].
    destruct (Nat.ltb_spec x (side n)) as [h1 | h1]; destruct (Nat.ltb_spec y (side n)) as [h2 | h2].
    + rewrite (d2xy_q0 n _ (xy2d_lt n y x h2 h1)), (IH y x h2 h1). reflexivity.
    + pose proof (xy2d_lt n x (y - side n) h1 ltac:(lia)) as hl.
      rewrite (d2xy_q1 n (cells n + xy2d n x (y - side n)) ltac:(lia) ltac:(lia)).
      replace (cells n + xy2d n x (y - side n) - cells n) with (xy2d n x (y - side n)) by lia.
      rewrite (IH x (y - side n) h1 ltac:(lia)). cbn [fst snd]. f_equal; lia.
    + pose proof (xy2d_lt n (side n - 1 - y) (side n - 1 - (x - side n)) ltac:(lia) ltac:(lia)) as hl.
      rewrite (d2xy_q3 n (3 * cells n + xy2d n (side n - 1 - y) (side n - 1 - (x - side n))) ltac:(lia)).
      replace (3 * cells n + xy2d n (side n - 1 - y) (side n - 1 - (x - side n)) - 3 * cells n)
        with (xy2d n (side n - 1 - y) (side n - 1 - (x - side n))) by lia.
      rewrite (IH (side n - 1 - y) (side n - 1 - (x - side n)) ltac:(lia) ltac:(lia)). cbn [fst snd]. f_equal; lia.
    + pose proof (xy2d_lt n (x - side n) (y - side n) ltac:(lia) ltac:(lia)) as hl.
      rewrite (d2xy_q2 n (2 * cells n + xy2d n (x - side n) (y - side n)) ltac:(lia) ltac:(lia)).
      replace (2 * cells n + xy2d n (x - side n) (y - side n) - 2 * cells n)
        with (xy2d n (x - side n) (y - side n)) by lia.
      rewrite (IH (x - side n) (y - side n) ltac:(lia) ltac:(lia)). cbn [fst snd]. f_equal; lia.
Qed.

(** Round trip, index side (hilbert2.round_trip_index). *)
Theorem xy2d_d2xy : forall n d, d < cells n -> xy2d n (fst (d2xy n d)) (snd (d2xy n d)) = d.
Proof.
  induction n as [| n IH]; intros d h.
  - simpl in *. lia.
  - change (cells (S n)) with (4 * cells n) in h.
    destruct (Nat.lt_ge_cases d (cells n)) as [h1 | h1].
    + rewrite (d2xy_q0 n d h1). destruct (d2xy_lt n d h1) as [a b].
      cbn [xy2d fst snd].
      destruct (Nat.ltb_spec (snd (d2xy n d)) (side n)); [| lia].
      destruct (Nat.ltb_spec (fst (d2xy n d)) (side n)); [| lia].
      apply IH; exact h1.
    + destruct (Nat.lt_ge_cases d (2 * cells n)) as [h2 | h2].
      * rewrite (d2xy_q1 n d h1 h2). destruct (d2xy_lt n (d - cells n) ltac:(lia)) as [a b].
        cbn [xy2d fst snd].
        destruct (Nat.ltb_spec (fst (d2xy n (d - cells n))) (side n)); [| lia].
        destruct (Nat.ltb_spec (snd (d2xy n (d - cells n)) + side n) (side n)); [lia |].
        replace (snd (d2xy n (d - cells n)) + side n - side n) with (snd (d2xy n (d - cells n))) by lia.
        rewrite (IH (d - cells n) ltac:(lia)). lia.
      * destruct (Nat.lt_ge_cases d (3 * cells n)) as [h3 | h3].
        -- rewrite (d2xy_q2 n d h2 h3). destruct (d2xy_lt n (d - 2 * cells n) ltac:(lia)) as [a b].
           cbn [xy2d fst snd].
           destruct (Nat.ltb_spec (fst (d2xy n (d - 2 * cells n)) + side n) (side n)); [lia |].
           destruct (Nat.ltb_spec (snd (d2xy n (d - 2 * cells n)) + side n) (side n)); [lia |].
           replace (fst (d2xy n (d - 2 * cells n)) + side n - side n)
             with (fst (d2xy n (d - 2 * cells n))) by lia.
           replace (snd (d2xy n (d - 2 * cells n)) + side n - side n)
             with (snd (d2xy n (d - 2 * cells n))) by lia.
           rewrite (IH (d - 2 * cells n) ltac:(lia)). lia.
        -- rewrite (d2xy_q3 n d h3). destruct (d2xy_lt n (d - 3 * cells n) ltac:(lia)) as [a b].
           cbn [xy2d fst snd].
           destruct (Nat.ltb_spec (side n + (side n - 1 - snd (d2xy n (d - 3 * cells n)))) (side n)); [lia |].
           destruct (Nat.ltb_spec (side n - 1 - fst (d2xy n (d - 3 * cells n))) (side n)); [| lia].
           replace (side n - 1 - (side n - 1 - fst (d2xy n (d - 3 * cells n))))
             with (fst (d2xy n (d - 3 * cells n))) by lia.
           replace (side n - 1 - (side n + (side n - 1 - snd (d2xy n (d - 3 * cells n))) - side n))
             with (snd (d2xy n (d - 3 * cells n))) by lia.
           rewrite (IH (d - 3 * cells n) ltac:(lia)). lia.
Qed.

(** The curve starts at the origin (hilbert2.curve_first). *)
Theorem d2xy_first : forall n, d2xy n 0 = (0, 0).
Proof.
  induction n as [| n IH]; [reflexivity |].
  rewrite (d2xy_q0 n 0 (cells_pos n)), IH. reflexivity.
Qed.

(** The curve ends at the far corner of the first axis (hilbert2.curve_last). *)
Theorem d2xy_last : forall n, d2xy n (cells n - 1) = (side n - 1, 0).
Proof.
  induction n as [| n IH]; [reflexivity |].
  pose proof (cells_pos n). pose proof (side_pos n).
  change (cells (S n)) with (4 * cells n). change (side (S n)) with (2 * side n).
  rewrite (d2xy_q3 n (4 * cells n - 1) ltac:(lia)).
  replace (4 * cells n - 1 - 3 * cells n) with (cells n - 1) by lia.
  rewrite IH. cbn [fst snd]. f_equal; lia.
Qed.

(** Locality: consecutive indices name cells at Manhattan distance 1 (hilbert2.locality). *)
Theorem d2xy_adjacent : forall n d, S d < cells n -> manhattan (d2xy n d) (d2xy n (S d)) = 1.
Proof.
  induction n as [| n IH]; intros d h.
  - simpl in h. lia.
  - change (cells (S n)) with (4 * cells n) in h.
    pose proof (cells_pos n). pose proof (side_pos n).
    unfold manhattan.
    destruct (Nat.lt_ge_cases (S d) (cells n)) as [h1 | h1].
    + pose proof (IH d h1) as ih. unfold manhattan in ih.
      rewrite (d2xy_q0 n d ltac:(lia)), (d2xy_q0 n (S d) h1). cbn [fst snd]. lia.
    + destruct (Nat.eq_dec (S d) (cells n)) as [e1 | e1].
      * rewrite (d2xy_q0 n d ltac:(lia)), (d2xy_q1 n (S d) ltac:(lia) ltac:(lia)).
        replace (S d - cells n) with 0 by lia. replace d with (cells n - 1) by lia.
        rewrite d2xy_first, d2xy_last. cbn [fst snd]. lia.
      * destruct (Nat.lt_ge_cases (S d) (2 * cells n)) as [h2 | h2].
        -- pose proof (IH (d - cells n) ltac:(lia)) as ih. unfold manhattan in ih.
           rewrite (d2xy_q1 n d ltac:(lia) ltac:(lia)), (d2xy_q1 n (S d) ltac:(lia) h2).
           replace (S d - cells n) with (S (d - cells n)) by lia. cbn [fst snd]. lia.
        -- destruct (Nat.eq_dec (S d) (2 * cells n)) as [e2 | e2].
           ++ rewrite (d2xy_q1 n d ltac:(lia) ltac:(lia)), (d2xy_q2 n (S d) ltac:(lia) ltac:(lia)).
              replace (S d - 2 * cells n) with 0 by lia. replace (d - cells n) with (cells n - 1) by lia.
              rewrite d2xy_first, d2xy_last. cbn [fst snd]. lia.
           ++ destruct (Nat.lt_ge_cases (S d) (3 * cells n)) as [h3 | h3].
              ** pose proof (IH (d - 2 * cells n) ltac:(lia)) as ih. unfold manhattan in ih.
                 rewrite (d2xy_q2 n d ltac:(lia) ltac:(lia)), (d2xy_q2 n (S d) ltac:(lia) h3).
                 replace (S d - 2 * cells n) with (S (d - 2 * cells n)) by lia. cbn [fst snd]. lia.
              ** destruct (Nat.eq_dec (S d) (3 * cells n)) as [e3 | e3].
                 --- rewrite (d2xy_q2 n d ltac:(lia) ltac:(lia)), (d2xy_q3 n (S d) ltac:(lia)).
                     replace (S d - 3 * cells n) with 0 by lia.
                     replace (d - 2 * cells n) with (cells n - 1) by lia.
                     rewrite d2xy_first, d2xy_last. cbn [fst snd]. lia.
                 --- pose proof (IH (d - 3 * cells n) ltac:(lia)) as ih. unfold manhattan in ih.
                     destruct (d2xy_lt n (d - 3 * cells n) ltac:(lia)) as [a b].
                     destruct (d2xy_lt n (S (d - 3 * cells n)) ltac:(lia)) as [a' b'].
                     rewrite (d2xy_q3 n d ltac:(lia)), (d2xy_q3 n (S d) ltac:(lia)).
                     replace (S d - 3 * cells n) with (S (d - 3 * cells n)) by lia. cbn [fst snd]. lia.
Qed.

(** Checked index to cell: an index outside the grid is refused (None), never sent to the origin. *)
Definition d2xyChecked (n d : nat) : option (nat * nat) :=
  if d <? cells n then Some (d2xy n d) else None.

(** Checked cell to index: a cell outside the grid is refused (None). *)
Definition xy2dChecked (n x y : nat) : option nat :=
  if (x <? side n) && (y <? side n) then Some (xy2d n x y) else None.

(** hilbert2.d2xy_refuses *)
Theorem d2xyChecked_refuses : forall n d, d2xyChecked n d = None <-> cells n <= d.
Proof.
  intros n d. unfold d2xyChecked.
  destruct (Nat.ltb_spec d (cells n)); split; intro hh; try discriminate; try lia; reflexivity.
Qed.

(** hilbert2.xy2d_refuses *)
Theorem xy2dChecked_refuses : forall n x y, xy2dChecked n x y = None <-> side n <= x \/ side n <= y.
Proof.
  intros n x y. unfold xy2dChecked.
  destruct (Nat.ltb_spec x (side n)); destruct (Nat.ltb_spec y (side n)); simpl;
    split; intro hh; try discriminate; try lia; reflexivity.
Qed.

(** Persist key: the sequence number and the mixed grid hash reduced onto the order-bits grid, then indexed
    by the curve (umst-urge persist_hilbert_index; the mixing of the grid hash is the caller's). *)
Definition persistKey (bits ucrs gridMix : nat) : nat :=
  xy2d bits (ucrs mod side bits) (gridMix mod side bits).

(** persist_key.decodes: the key decodes to the reduced coordinates. *)
Theorem persistKey_decodes : forall bits ucrs gridMix,
  d2xy bits (persistKey bits ucrs gridMix) = (ucrs mod side bits, gridMix mod side bits).
Proof.
  intros bits ucrs gridMix. unfold persistKey. pose proof (side_pos bits).
  apply d2xy_xy2d; apply Nat.mod_upper_bound; lia.
Qed.

(** persist_key.collides: two sequence numbers one side apart share a key, so the key is not injective in the
    sequence number and a store keyed by it alone would merge two snapshots. *)
Theorem persistKey_collides : forall bits ucrs gridMix,
  ucrs <> ucrs + side bits /\ persistKey bits ucrs gridMix = persistKey bits (ucrs + side bits) gridMix.
Proof.
  intros bits ucrs gridMix. pose proof (side_pos bits). split; [lia |].
  unfold persistKey. rewrite <- (Nat.Div0.add_mod_idemp_r ucrs (side bits)), Nat.Div0.mod_same, Nat.add_0_r.
  reflexivity.
Qed.
