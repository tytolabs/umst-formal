(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(* ===================================================================== *)
(*  UMST-Formal: Web.v                                                    *)
(*                                                                        *)
(*  Twin of Lean/Web.lean: the informational web state, its integrated    *)
(*  discrepancy D_web_int = fidelity - lambda*complexity - mu*rendering,  *)
(*  admissibility D_web_int >= -eps, the Landauer rendering floor taken   *)
(*  from the erase case of the one predicate SecondLaw (Coq/Process.v),   *)
(*  the gated Kleisli arrows and the monotone accessibility and           *)
(*  performance hooks. The decimal fixtures of Lean (0.5, 0.6, 0.4) are   *)
(*  the same rationals here (1/2, 6/10, 4/10). The n-bit floor indexes    *)
(*  the erasures by nat below n where Lean indexes them by Fin n.         *)
(*  Zero Axiom, Parameter or Admitted.                                    *)
(* ===================================================================== *)

From Stdlib Require Import Reals Lra Lia.
Require Import UMSTFormal.Process.

Open Scope R_scope.

Definition defaultComplexityWeight : R := 1.
Definition defaultLandauerWeight : R := 1.
Definition defaultIntTolerance : R := 1 / 10 ^ 9.

Record MonotoneHooks : Type := mkHooks {
  accessibilityCoverage : R;
  perfBudgetConsumed : R
}.

Record WebStateTensor : Type := mkWeb {
  intentFidelity : R;
  complexityCost : R;
  landauerRendering : R;
  complexityWeight : R;
  landauerWeight : R;
  monotone : option MonotoneHooks
}.

Definition D_web_int (s : WebStateTensor) : R :=
  intentFidelity s - complexityWeight s * complexityCost s - landauerWeight s * landauerRendering s.

Definition isAdmissible (s : WebStateTensor) (eps : R) : Prop := D_web_int s >= - eps.

Definition informationalSecondLaw (s : WebStateTensor) (eps : R) : Prop := isAdmissible s eps.

Definition neutral : WebStateTensor :=
  mkWeb 1 0 0 defaultComplexityWeight defaultLandauerWeight None.

Definition heavyPresentation : WebStateTensor :=
  mkWeb (1 / 2) (6 / 10) (1 / 2) defaultComplexityWeight defaultLandauerWeight None.

Theorem D_web_int_neutral : D_web_int neutral = 1.
Proof. unfold D_web_int, neutral, defaultComplexityWeight, defaultLandauerWeight; simpl; ring. Qed.

Theorem D_web_int_heavy : D_web_int heavyPresentation = - (6 / 10).
Proof. unfold D_web_int, heavyPresentation, defaultComplexityWeight, defaultLandauerWeight; simpl; field. Qed.

Lemma defaultIntTolerance_value : defaultIntTolerance = 1 / 1000000000.
Proof. unfold defaultIntTolerance; simpl; field. Qed.

Theorem neutral_admissible : isAdmissible neutral defaultIntTolerance.
Proof. unfold isAdmissible; rewrite D_web_int_neutral, defaultIntTolerance_value; lra. Qed.

Theorem heavy_inadmissible : ~ isAdmissible heavyPresentation defaultIntTolerance.
Proof. unfold isAdmissible; rewrite D_web_int_heavy, defaultIntTolerance_value; lra. Qed.

(** The erase case of the one predicate at the uniform bit. *)
Definition physicalSecondLawUniformBinary (e : ErasureProcess) : Prop := SecondLaw (erase e) (erasure uniform2).

Record WebRenderWitness : Type := mkRender {
  proc : ErasureProcess;
  bits : { b : R | 0 <= b }
}.

Theorem web_rendering_single_bit_floor (w : WebRenderWitness) :
  physicalSecondLawUniformBinary (proc w) -> proj1_sig (bits w) = 1 ->
  work (proc w) >= bathTemp (erasureBath (proc w)) * ln 2.
Proof. intros hSL _. apply Rle_ge, landauerBound, hSL. Qed.

(** Total work of the first n erasures. *)
Fixpoint totalWork (n : nat) (procs : nat -> ErasureProcess) : R :=
  match n with
  | O => 0
  | S k => totalWork k procs + work (procs k)
  end.

Theorem web_rendering_n_bit_floor (n : nat) (T : R) (procs : nat -> ErasureProcess) :
  0 < T ->
  (forall i, (i < n)%nat -> bathTemp (erasureBath (procs i)) = T) ->
  (forall i, (i < n)%nat -> physicalSecondLawUniformBinary (procs i)) ->
  totalWork n procs >= INR n * (T * ln 2).
Proof.
  intros _ hbath hSL. induction n as [| k IH]; simpl totalWork.
  - simpl; lra.
  - assert (hk : bathTemp (erasureBath (procs k)) * ln 2 <= work (procs k))
      by (apply landauerBound, hSL; lia).
    rewrite (hbath k ltac:(lia)) in hk.
    assert (IH' : totalWork k procs >= INR k * (T * ln 2))
      by (apply IH; intros i hi; [apply hbath | apply hSL]; lia).
    rewrite S_INR. lra.
Qed.

Theorem landauer_rendering_embeds_physical (w : WebRenderWitness) :
  physicalSecondLawUniformBinary (proc w) -> proj1_sig (bits w) = 1 ->
  bathTemp (erasureBath (proc w)) * ln 2 <= work (proc w).
Proof. intros hSL hbit. apply Rge_le, (web_rendering_single_bit_floor w hSL hbit). Qed.

Theorem D_web_int_nonneg_of_landauer_bound (s : WebStateTensor) :
  0 <= intentFidelity s ->
  complexityWeight s * complexityCost s <= intentFidelity s ->
  landauerWeight s * landauerRendering s <= intentFidelity s - complexityWeight s * complexityCost s ->
  0 <= D_web_int s.
Proof. intros _ _ h. unfold D_web_int. lra. Qed.

Theorem admissible_of_nonneg (s : WebStateTensor) (eps : R) :
  0 <= D_web_int s -> 0 <= eps -> isAdmissible s eps.
Proof. intros h he. unfold isAdmissible. lra. Qed.

(** Kleisli arrows over web states; the tolerance indexes the arrow type as in Lean. *)
Definition WebKleisliArrow (_eps : R) : Type := WebStateTensor -> option WebStateTensor.

Definition WebWellTyped (eps : R) (f : WebKleisliArrow eps) : Prop :=
  forall s s', f s = Some s' -> isAdmissible s' eps.

Definition webGateCheck (s : WebStateTensor) (eps : R) : bool :=
  if Rge_dec (D_web_int s) (- eps) then true else false.

Definition makeWebGateArrow (eps : R) (propose : WebStateTensor -> WebStateTensor) : WebKleisliArrow eps :=
  fun s => let s' := propose s in if webGateCheck s' eps then Some s' else None.

Theorem webGateCheck_true_iff (s : WebStateTensor) (eps : R) :
  webGateCheck s eps = true <-> isAdmissible s eps.
Proof.
  unfold webGateCheck, isAdmissible. destruct (Rge_dec (D_web_int s) (- eps)) as [h | h];
    split; intro x; auto; try discriminate; contradiction.
Qed.

Theorem makeWebGateArrowWellTyped (eps : R) (propose : WebStateTensor -> WebStateTensor) :
  WebWellTyped eps (makeWebGateArrow eps propose).
Proof.
  intros s s' h. unfold makeWebGateArrow in h.
  destruct (webGateCheck (propose s) eps) eqn:hg; [| discriminate].
  injection h as <-. apply webGateCheck_true_iff, hg.
Qed.

Definition webKleisliCompose (eps : R) (f g : WebKleisliArrow eps) : WebKleisliArrow eps :=
  fun s => match f s with None => None | Some s' => g s' end.

Theorem webKleisliComposeWellTyped (eps : R) (f g : WebKleisliArrow eps) :
  WebWellTyped eps f -> WebWellTyped eps g -> WebWellTyped eps (webKleisliCompose eps f g).
Proof.
  intros _ hg s s'' h. unfold webKleisliCompose in h.
  destruct (f s) as [s' |]; [exact (hg s' s'' h) | discriminate].
Qed.

Theorem web_kleisliComposeWellTyped (eps : R) (f g : WebKleisliArrow eps) :
  WebWellTyped eps f -> WebWellTyped eps g -> WebWellTyped eps (webKleisliCompose eps f g).
Proof. exact (webKleisliComposeWellTyped eps f g). Qed.

Definition monotoneBaseline : MonotoneHooks := mkHooks 1 0.
Definition monotoneDegraded : MonotoneHooks := mkHooks (4 / 10) (6 / 10).

Definition monotoneHooksInBounds (h : MonotoneHooks) : Prop :=
  0 <= accessibilityCoverage h /\ accessibilityCoverage h <= 1 /\
  0 <= perfBudgetConsumed h /\ perfBudgetConsumed h <= 1.

Definition monotoneTransitionRespects (prior next : MonotoneHooks) : Prop :=
  monotoneHooksInBounds next /\ monotoneHooksInBounds prior /\
  accessibilityCoverage prior <= accessibilityCoverage next /\
  perfBudgetConsumed prior <= perfBudgetConsumed next.

Definition transitionRespectsMonotone (prior next : WebStateTensor) : Prop :=
  match monotone prior, monotone next with
  | Some p, Some n => monotoneTransitionRespects p n
  | _, _ => True
  end.

Theorem accessibility_monotonic (prior next : MonotoneHooks) :
  monotoneTransitionRespects prior next -> accessibilityCoverage prior <= accessibilityCoverage next.
Proof. intros (_ & _ & h & _). exact h. Qed.

Theorem transitionRespectsMonotone_accessibility (prior next : WebStateTensor) (p n : MonotoneHooks) :
  monotone prior = Some p -> monotone next = Some n -> transitionRespectsMonotone prior next ->
  accessibilityCoverage p <= accessibilityCoverage n.
Proof.
  intros hp hn h. unfold transitionRespectsMonotone in h. rewrite hp, hn in h.
  exact (accessibility_monotonic p n h).
Qed.

Theorem perf_budget_monotonic (prior next : MonotoneHooks) :
  monotoneTransitionRespects prior next -> perfBudgetConsumed prior <= perfBudgetConsumed next.
Proof. intros (_ & _ & _ & h). exact h. Qed.

Theorem monotoneBaseline_inBounds : monotoneHooksInBounds monotoneBaseline.
Proof. unfold monotoneHooksInBounds, monotoneBaseline; simpl; lra. Qed.

Theorem monotoneDegraded_inBounds : monotoneHooksInBounds monotoneDegraded.
Proof. unfold monotoneHooksInBounds, monotoneDegraded; simpl; lra. Qed.

Theorem monotone_transition_transitive (h0 h1 h2 : MonotoneHooks) :
  monotoneTransitionRespects h0 h1 -> monotoneTransitionRespects h1 h2 -> monotoneTransitionRespects h0 h2.
Proof.
  intros (_ & hb0 & ha01 & hp01) (hb2 & _ & ha12 & hp12).
  repeat split; try apply hb2; try apply hb0; lra.
Qed.

Theorem monotone_orthogonal_to_admissibility :
  isAdmissible neutral defaultIntTolerance /\
  ~ isAdmissible heavyPresentation defaultIntTolerance /\
  monotoneHooksInBounds monotoneDegraded.
Proof. exact (conj neutral_admissible (conj heavy_inadmissible monotoneDegraded_inBounds)). Qed.

Definition neutralWithMonotone : WebStateTensor :=
  mkWeb 1 0 0 defaultComplexityWeight defaultLandauerWeight (Some monotoneBaseline).

Theorem D_web_int_neutralWithMonotone : D_web_int neutralWithMonotone = D_web_int neutral.
Proof. reflexivity. Qed.

Theorem neutral_with_monotone_admissible : isAdmissible neutralWithMonotone defaultIntTolerance.
Proof. unfold isAdmissible; rewrite D_web_int_neutralWithMonotone; exact neutral_admissible. Qed.

Theorem monotone_transition_rejects_a11y_regression :
  ~ monotoneTransitionRespects monotoneBaseline (mkHooks (1 / 2) (perfBudgetConsumed monotoneBaseline)).
Proof. intro h. apply accessibility_monotonic in h. simpl in h. lra. Qed.

Theorem transitionRespectsMonotone_trans_chained (s s' s'' : WebStateTensor) (p m n : MonotoneHooks) :
  monotone s = Some p -> monotone s' = Some m -> monotone s'' = Some n ->
  transitionRespectsMonotone s s' -> transitionRespectsMonotone s' s'' -> transitionRespectsMonotone s s''.
Proof.
  intros hp hm hn h01 h12. unfold transitionRespectsMonotone in *.
  rewrite hp, hm in h01. rewrite hm, hn in h12. rewrite hp, hn.
  exact (monotone_transition_transitive p m n h01 h12).
Qed.

Definition WebMonotoneWellTyped (eps : R) (f : WebKleisliArrow eps) : Prop :=
  forall s s', f s = Some s' -> transitionRespectsMonotone s s'.
