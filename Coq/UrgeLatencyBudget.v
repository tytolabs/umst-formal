(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)

(* ================================================================== *)
(*  UMST-Formal: UrgeLatencyBudget.v                                   *)
(*                                                                     *)
(*  Constructive Coq twin of Lean/Urge/LatencyBudget.lean              *)
(*  (1 def_prop + 18 theorems = 19 declarations).                      *)
(* ================================================================== *)

From Stdlib Require Import Arith Bool PeanoNat Lia.

Definition interactiveBudgetMs : nat := 16.
Definition localCommitBudgetMs : nat := 100.
Definition mergeRecoveryBudgetMs : nat := 1000.
Definition backgroundBudgetMs : nat := 10000.

Inductive LatencyBudgetTier : Type :=
  | Interactive
  | LocalCommit
  | MergeRecovery
  | Background.

Definition latencyTierBudgetMs (t : LatencyBudgetTier) : nat :=
  match t with
  | Interactive   => interactiveBudgetMs
  | LocalCommit   => localCommitBudgetMs
  | MergeRecovery => mergeRecoveryBudgetMs
  | Background    => backgroundBudgetMs
  end.

Theorem latencyTier_interactive_budget :
  latencyTierBudgetMs Interactive = interactiveBudgetMs.
Proof. reflexivity. Qed.

Theorem latencyTier_localCommit_budget :
  latencyTierBudgetMs LocalCommit = localCommitBudgetMs.
Proof. reflexivity. Qed.

Theorem latencyTier_mergeRecovery_budget :
  latencyTierBudgetMs MergeRecovery = mergeRecoveryBudgetMs.
Proof. reflexivity. Qed.

Theorem latencyTier_background_budget :
  latencyTierBudgetMs Background = backgroundBudgetMs.
Proof. reflexivity. Qed.

Record LatencyBudgetCandidate := mkLatencyBudgetCandidate {
  lbc_tier               : LatencyBudgetTier;
  lbc_surrogateMs        : nat;
  lbc_claimsWallClockSla : bool;
  lbc_claimsPhysicsGreen : bool;
}.

Record LatencyBudgetWitness := mkLatencyBudgetWitness {
  lbw_tier           : LatencyBudgetTier;
  lbw_budgetMs       : nat;
  lbw_surrogateMs    : nat;
  lbw_typedPredicate : bool;
}.

Record LatencyBudgetMorphismWitness := mkLatencyBudgetMorphismWitness {
  lbmw_tier           : LatencyBudgetTier;
  lbmw_budgetMs       : nat;
  lbmw_surrogateMs    : nat;
  lbmw_typedPredicate : bool;
}.

Record LatencyBudgetMorphism := mkLatencyBudgetMorphism {
  lbm_from               : LatencyBudgetCandidate;
  lbm_witness            : LatencyBudgetMorphismWitness;
  lbm_excitementSelected : bool;
}.

Inductive LatencyBudgetRefusal : Type :=
  | BudgetExceeded (surrogateMs budgetMs : nat)
  | WallClockSlaTheater
  | PhysicsGreenInvent
  | UnboundedLatencyRatioTheater
  | GateRejected (surrogateMs : nat).

Inductive LatencyBudgetVerdict : Type :=
  | AdmitOk
  | WallClockSlaRefused
  | PhysicsGreenRefused
  | RatioTheaterRefused
  | Inadmissible.

Record LatencyAdmissibilityConjunct := mkLatencyAdmissibilityConjunct {
  lac_gateOk              : bool;
  lac_typedPredicate      : bool;
  lac_excitementPreserves : bool;
}.

Definition latencyConjunctAdmits (c : LatencyAdmissibilityConjunct) : bool :=
  andb (andb (lac_gateOk c) (lac_typedPredicate c)) (lac_excitementPreserves c).

Definition latencyBudgetAdmitPred (c : LatencyBudgetCandidate) : bool :=
  match lbc_claimsWallClockSla c, lbc_claimsPhysicsGreen c with
  | true, _ => false
  | _, true => false
  | false, false => Nat.leb (lbc_surrogateMs c) (latencyTierBudgetMs (lbc_tier c))
  end.

Definition evaluateWallClockSlaOperation (claimsWallClock : bool) : LatencyBudgetVerdict :=
  if claimsWallClock then WallClockSlaRefused else AdmitOk.

Definition evaluateLatencyBudgetAdmit (c : LatencyBudgetCandidate)
    : LatencyBudgetWitness + LatencyBudgetRefusal :=
  if lbc_claimsPhysicsGreen c then
    inr PhysicsGreenInvent
  else if lbc_claimsWallClockSla c then
    inr WallClockSlaTheater
  else
    let budgetMs := latencyTierBudgetMs (lbc_tier c) in
    let surrogateMs := lbc_surrogateMs c in
    if Nat.leb surrogateMs budgetMs then
      inl (mkLatencyBudgetWitness (lbc_tier c) budgetMs surrogateMs true)
    else
      inr (BudgetExceeded surrogateMs budgetMs).

Definition witnessFromCandidate (_c : LatencyBudgetCandidate) (w : LatencyBudgetWitness)
    : LatencyBudgetMorphismWitness :=
  mkLatencyBudgetMorphismWitness
    (lbw_tier w) (lbw_budgetMs w) (lbw_surrogateMs w) (lbw_typedPredicate w).

Definition applyLatencyBudgetMorphismAdmitted (candidate : LatencyBudgetCandidate)
    (excitementSelected : bool) (w : LatencyBudgetWitness) : LatencyBudgetMorphism :=
  mkLatencyBudgetMorphism candidate (witnessFromCandidate candidate w) excitementSelected.

Definition applyLatencyBudgetMorphism (candidate : LatencyBudgetCandidate)
    (conjunct : LatencyAdmissibilityConjunct) (excitementSelected : bool)
    : LatencyBudgetMorphism + LatencyBudgetRefusal :=
  if negb (latencyConjunctAdmits conjunct) then
    inr (GateRejected (lbc_surrogateMs candidate))
  else if negb (lac_typedPredicate conjunct) then
    inr WallClockSlaTheater
  else if negb excitementSelected then
    inr (BudgetExceeded (lbc_surrogateMs candidate) (latencyTierBudgetMs (lbc_tier candidate)))
  else
    match evaluateLatencyBudgetAdmit candidate with
    | inl w => inl (applyLatencyBudgetMorphismAdmitted candidate excitementSelected w)
    | inr r => inr r
    end.

Definition budgetWitnessFor (t : LatencyBudgetTier) : LatencyBudgetWitness :=
  mkLatencyBudgetWitness t (latencyTierBudgetMs t) 0 true.

Theorem budgetWitnessFor_typed (t : LatencyBudgetTier) :
  lbw_typedPredicate (budgetWitnessFor t) = true.
Proof. reflexivity. Qed.

Theorem budgetWitnessFor_budget (t : LatencyBudgetTier) :
  lbw_budgetMs (budgetWitnessFor t) = latencyTierBudgetMs t.
Proof. reflexivity. Qed.

Definition checkTypedBudget (t : LatencyBudgetTier) (surrogateMs : nat)
    : LatencyBudgetWitness + LatencyBudgetRefusal :=
  evaluateLatencyBudgetAdmit (mkLatencyBudgetCandidate t surrogateMs false false).

Theorem checkTypedBudget_ok (t : LatencyBudgetTier) (surrogateMs : nat)
    (h : surrogateMs <= latencyTierBudgetMs t) :
  checkTypedBudget t surrogateMs =
    inl (mkLatencyBudgetWitness t (latencyTierBudgetMs t) surrogateMs true).
Proof.
  unfold checkTypedBudget, evaluateLatencyBudgetAdmit. simpl.
  rewrite (proj2 (Nat.leb_le surrogateMs (latencyTierBudgetMs t)) h).
  reflexivity.
Qed.

Theorem checkTypedBudget_exceeded (t : LatencyBudgetTier) (surrogateMs : nat)
    (h : latencyTierBudgetMs t < surrogateMs) :
  checkTypedBudget t surrogateMs =
    inr (BudgetExceeded surrogateMs (latencyTierBudgetMs t)).
Proof.
  unfold checkTypedBudget, evaluateLatencyBudgetAdmit. simpl.
  rewrite (proj2 (Nat.leb_gt surrogateMs (latencyTierBudgetMs t)) h).
  reflexivity.
Qed.

Theorem evaluate_wall_clock_sla_refused :
  evaluateWallClockSlaOperation true = WallClockSlaRefused.
Proof. reflexivity. Qed.

Theorem evaluate_wall_clock_sla_ok :
  evaluateWallClockSlaOperation false = AdmitOk.
Proof. reflexivity. Qed.

Record LatencyHistoryMove := mkLatencyHistoryMove {
  lhm_gateChecked    : Prop;
  lhm_typedPredicate : Prop;
  lhm_excitementOk   : Prop;
}.

Definition admissibleLatencyBudget (h : LatencyHistoryMove) : Prop :=
  lhm_gateChecked h /\ lhm_typedPredicate h /\ lhm_excitementOk h.

Definition latencyFixtureInteractiveCandidate : LatencyBudgetCandidate :=
  mkLatencyBudgetCandidate Interactive 10 false false.

Definition latencyFixtureLocalCommitCandidate : LatencyBudgetCandidate :=
  mkLatencyBudgetCandidate LocalCommit 80 false false.

Definition latencyFixtureOverBudgetCandidate : LatencyBudgetCandidate :=
  mkLatencyBudgetCandidate LocalCommit (localCommitBudgetMs + 1) false false.

Definition latencyFixtureWallClockCandidate : LatencyBudgetCandidate :=
  mkLatencyBudgetCandidate LocalCommit 50 true false.

Definition latencyFixtureConjunct : LatencyAdmissibilityConjunct :=
  mkLatencyAdmissibilityConjunct true true true.

Theorem latencyFixture_interactive_admits :
  evaluateLatencyBudgetAdmit latencyFixtureInteractiveCandidate =
    inl (mkLatencyBudgetWitness Interactive interactiveBudgetMs 10 true).
Proof. reflexivity. Qed.

Theorem latencyFixture_localCommit_admits :
  evaluateLatencyBudgetAdmit latencyFixtureLocalCommitCandidate =
    inl (mkLatencyBudgetWitness LocalCommit localCommitBudgetMs 80 true).
Proof. reflexivity. Qed.

Theorem latencyFixture_over_budget_refused :
  evaluateLatencyBudgetAdmit latencyFixtureOverBudgetCandidate =
    inr (BudgetExceeded (localCommitBudgetMs + 1) localCommitBudgetMs).
Proof. reflexivity. Qed.

Theorem latencyFixture_wall_clock_refused :
  evaluateLatencyBudgetAdmit latencyFixtureWallClockCandidate =
    inr WallClockSlaTheater.
Proof. reflexivity. Qed.

Theorem latencyFixture_apply_morphism_ok :
  applyLatencyBudgetMorphism latencyFixtureLocalCommitCandidate latencyFixtureConjunct true =
    inl (applyLatencyBudgetMorphismAdmitted latencyFixtureLocalCommitCandidate true
           (mkLatencyBudgetWitness LocalCommit localCommitBudgetMs 80 true)).
Proof. reflexivity. Qed.

Theorem latencyFixture_admit_pred_within_tier :
  latencyBudgetAdmitPred latencyFixtureLocalCommitCandidate = true.
Proof. reflexivity. Qed.

Theorem latencyFixture_admit_pred_wall_clock_false :
  latencyBudgetAdmitPred latencyFixtureWallClockCandidate = false.
Proof. reflexivity. Qed.

Theorem latency_budget_positive_refuse_not_silent :
  evaluateWallClockSlaOperation true <> AdmitOk.
Proof. discriminate. Qed.
