(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(** Twin of Lean/PrimeSpectralCategory.lean: the guidance endofunctor acts on guided states by filtering the
    auxiliary channel and leaves the thermodynamic state unchanged; it preserves identity and composition, the gate
    projection is natural for it, and the gate check, its soundness and the admissibility it yields are invariant
    under it. Over Coq/PrimeSpectralGuidance.v and the gate of Coq/Concrete/Gate.v; zero Axiom, Parameter or
    open proof obligations. *)

Require Import UMSTFormal.Gate UMSTFormal.PrimeSpectralGuidance.

(** The endofunctor's action: filter the auxiliary channel, keep the thermodynamic state. *)
Definition GuidanceF_map {n : nat} (f : MultiplicativeChannel n -> MultiplicativeChannel n) (g : GuidedState n) :
  GuidedState n := applyChannelFilter g f.

Theorem GuidanceF_id_map {n : nat} (g : GuidedState n) : GuidanceF_map (fun c => c) g = g.
Proof. destruct g. reflexivity. Qed.

Theorem GuidanceF_map_comp {n : nat} (f g : MultiplicativeChannel n -> MultiplicativeChannel n) (s : GuidedState n) :
  GuidanceF_map (fun c => f (g c)) s = GuidanceF_map f (GuidanceF_map g s).
Proof. destruct s. reflexivity. Qed.

Theorem gate_projection_naturality {n : nat} (f : MultiplicativeChannel n -> MultiplicativeChannel n)
  (g : GuidedState n) : gateProjection (GuidanceF_map f g) = gateProjection g.
Proof. destruct g. reflexivity. Qed.

Theorem gateCheck_guidance_naturality {n : nat} (f : MultiplicativeChannel n -> MultiplicativeChannel n)
  (g t : GuidedState n) :
  gate_check (guidedThermo (GuidanceF_map f g)) (guidedThermo (GuidanceF_map f t)) =
    gate_check (guidedThermo g) (guidedThermo t).
Proof. destruct g, t. reflexivity. Qed.

Theorem gateCheckSound_guidance {n : nat} (f : MultiplicativeChannel n -> MultiplicativeChannel n)
  (g t : GuidedState n) (h : gate_check (guidedThermo g) (guidedThermo t) = true) :
  gate_check (guidedThermo (GuidanceF_map f g)) (guidedThermo (GuidanceF_map f t)) = true.
Proof. rewrite gateCheck_guidance_naturality. exact h. Qed.

Theorem admissible_of_gateCheck_guidance {n : nat} (f : MultiplicativeChannel n -> MultiplicativeChannel n)
  (g t : GuidedState n) (h : gate_check (guidedThermo g) (guidedThermo t) = true) :
  admissible (guidedThermo (GuidanceF_map f g)) (guidedThermo (GuidanceF_map f t)).
Proof. apply gate_check_sound. apply gateCheckSound_guidance. exact h. Qed.
