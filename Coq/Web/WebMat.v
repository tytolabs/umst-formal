(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ===================================================================== *)
(*  UMST-Formal: Web/WebMat.v                                             *)
(*                                                                        *)
(*  Twin of Lean/Web/WebMat.lean: the thin category WebMat of web states  *)
(*  whose arrows witness admissibility of their target, the proposal      *)
(*  endofunctor and the gate natural transformation GateNT. Lean equates  *)
(*  two arrows by definitional proof irrelevance; here an arrow carries   *)
(*  its witness as the boolean gate equation webGateCheck next eps =      *)
(*  true, equivalent to isAdmissible by webGateCheck_true_iff, whose      *)
(*  proofs are unique by Eqdep_dec (no axiom), so the category laws are   *)
(*  the same equalities. Zero Axiom, Parameter or Admitted.               *)
(* ===================================================================== *)

From Stdlib Require Import Reals Lra Eqdep_dec Bool.
Require Import UMSTFormal.Process UMSTFormal.Web.

Open Scope R_scope.

Definition Obj : Type := WebStateTensor.

Record Hom (eps : R) (prior next : Obj) : Type := mkHom { gate_ok : webGateCheck next eps = true }.

Arguments mkHom {eps prior next} _.
Arguments gate_ok {eps prior next} _.

Lemma hom_ext (eps : R) (s t : Obj) (f g : Hom eps s t) : f = g.
Proof.
  destruct f as [pf], g as [pg]. f_equal. apply UIP_dec, bool_dec.
Qed.

Definition hom_admissible {eps : R} {s t : Obj} (f : Hom eps s t) : isAdmissible t eps :=
  proj1 (webGateCheck_true_iff t eps) (gate_ok f).

Definition idHom (eps : R) (s : Obj) (h : isAdmissible s eps) : Hom eps s s :=
  mkHom (proj2 (webGateCheck_true_iff s eps) h).

Definition compHom (eps : R) {s s' s'' : Obj} (_f : Hom eps s s') (g : Hom eps s' s'') : Hom eps s s'' :=
  mkHom (gate_ok g).

Theorem hom_id_comp (eps : R) (s t : Obj) (f : Hom eps s t) (hs : isAdmissible s eps) :
  compHom eps (idHom eps s hs) f = f.
Proof. apply hom_ext. Qed.

Theorem hom_comp_id (eps : R) (s t : Obj) (f : Hom eps s t) (h : isAdmissible t eps) :
  compHom eps f (idHom eps t h) = f.
Proof. apply hom_ext. Qed.

Theorem hom_comp_assoc (eps : R) (s s' s'' s''' : Obj)
  (f : Hom eps s s') (g : Hom eps s' s'') (h : Hom eps s'' s''') :
  compHom eps (compHom eps f g) h = compHom eps f (compHom eps g h).
Proof. apply hom_ext. Qed.

Definition ProposalPreserves (eps : R) (propose : Obj -> Obj) : Prop :=
  forall s, isAdmissible s eps -> isAdmissible (propose s) eps.

Definition mapObj (propose : Obj -> Obj) (s : Obj) : Obj := propose s.

Definition mapHom (propose : Obj -> Obj) {eps : R} (h : ProposalPreserves eps propose)
  {s t : Obj} (f : Hom eps s t) : Hom eps (propose s) (propose t) :=
  mkHom (proj2 (webGateCheck_true_iff (propose t) eps) (h t (hom_admissible f))).

Theorem proposal_map_id (eps : R) (propose : Obj -> Obj) (h : ProposalPreserves eps propose)
  (s : Obj) (hs : isAdmissible s eps) :
  mapHom propose h (idHom eps s hs) = idHom eps (propose s) (h s hs).
Proof. apply hom_ext. Qed.

Theorem proposal_map_comp (eps : R) (propose : Obj -> Obj) (h : ProposalPreserves eps propose)
  (s s' s'' : Obj) (f : Hom eps s s') (g : Hom eps s' s'') :
  mapHom propose h (compHom eps f g) = compHom eps (mapHom propose h f) (mapHom propose h g).
Proof. apply hom_ext. Qed.

Theorem proposal_mapObj_comp (propose g : Obj -> Obj) (s : Obj) :
  mapObj (fun x => propose (g x)) s = mapObj propose (mapObj g s).
Proof. reflexivity. Qed.

Definition classify (eps : R) (propose : Obj -> Obj) (s : Obj) : option Obj := makeWebGateArrow eps propose s.

Definition gateNT (eps : R) (propose : Obj -> Obj) (s : Obj) : option Obj := classify eps propose s.

Theorem gateNT_def (eps : R) (propose : Obj -> Obj) (s : Obj) :
  gateNT eps propose s = (let s' := propose s in if webGateCheck s' eps then Some s' else None).
Proof. reflexivity. Qed.

Theorem gateNT_eq_makeWebGateArrow (eps : R) (propose : Obj -> Obj) (s : Obj) :
  gateNT eps propose s = makeWebGateArrow eps propose s.
Proof. reflexivity. Qed.

Theorem gateNT_some_iff (eps : R) (propose : Obj -> Obj) (s : Obj) :
  (exists s', gateNT eps propose s = Some s') <-> isAdmissible (propose s) eps.
Proof.
  rewrite <- webGateCheck_true_iff. unfold gateNT, classify, makeWebGateArrow.
  destruct (webGateCheck (propose s) eps); split.
  - intros _; reflexivity.
  - intros _; exists (propose s); reflexivity.
  - intros (s' & h); discriminate.
  - intro h; discriminate.
Qed.

Theorem gateNT_wellTyped (eps : R) (propose : Obj -> Obj) : WebWellTyped eps (makeWebGateArrow eps propose).
Proof. exact (makeWebGateArrowWellTyped eps propose). Qed.

Theorem gateNT_natural_step (eps : R) (propose : Obj -> Obj) (h : ProposalPreserves eps propose)
  (s t : Obj) (f : Hom eps s t) :
  isAdmissible (propose t) eps /\ gateNT eps propose t = Some (propose t).
Proof.
  pose proof (h t (hom_admissible f)) as ht. split; [exact ht |].
  unfold gateNT, classify, makeWebGateArrow. rewrite (proj2 (webGateCheck_true_iff _ _) ht). reflexivity.
Qed.

Theorem gateNT_natural (eps : R) (propose : Obj -> Obj) (h : ProposalPreserves eps propose)
  (s t : Obj) (f : Hom eps s t) :
  gateNT eps propose t = Some (propose t).
Proof. exact (proj2 (gateNT_natural_step eps propose h s t f)). Qed.

Theorem gateNT_on_mapObj (eps : R) (propose : Obj -> Obj) (t : Obj) :
  gateNT eps propose (mapObj propose t) = makeWebGateArrow eps propose (propose t).
Proof. reflexivity. Qed.

Theorem neutral_idHom : Hom defaultIntTolerance neutral neutral.
Proof. exact (idHom defaultIntTolerance neutral neutral_admissible). Defined.

Theorem gateNT_rejects_heavy (propose : Obj -> Obj) :
  propose neutral = heavyPresentation -> gateNT defaultIntTolerance propose neutral = None.
Proof.
  intro hh. unfold gateNT, classify, makeWebGateArrow. rewrite hh.
  destruct (webGateCheck heavyPresentation defaultIntTolerance) eqn:hg; [| reflexivity].
  exfalso. exact (heavy_inadmissible (proj1 (webGateCheck_true_iff _ _) hg)).
Qed.

Theorem ProposalPreserves_id (eps : R) : ProposalPreserves eps (fun x => x).
Proof. intros s h. exact h. Qed.

Theorem gateNT_accepts_neutral_id (s : Obj) :
  s = neutral -> gateNT defaultIntTolerance (fun x => x) s = Some neutral.
Proof.
  intros ->. unfold gateNT, classify, makeWebGateArrow.
  rewrite (proj2 (webGateCheck_true_iff _ _) neutral_admissible). reflexivity.
Qed.

Theorem proposal_gate_functoriality_neutral_gate :
  gateNT defaultIntTolerance (fun x => x) neutral = Some neutral.
Proof. exact (gateNT_accepts_neutral_id neutral eq_refl). Qed.

Theorem proposal_gate_functoriality_neutral_map :
  mapHom (fun x => x) (ProposalPreserves_id defaultIntTolerance)
    (idHom defaultIntTolerance neutral neutral_admissible) =
  idHom defaultIntTolerance neutral (ProposalPreserves_id defaultIntTolerance neutral neutral_admissible).
Proof. apply hom_ext. Qed.

Theorem ProposalPreserves_const (eps : R) (t : Obj) :
  isAdmissible t eps -> ProposalPreserves eps (fun _ => t).
Proof. intros ht s _. exact ht. Qed.
