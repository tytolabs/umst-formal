-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- Twin of Lean/Urge/FrugalMi.lean, Coq/UrgeFrugalMi.v and Agda/UrgeFrugalMi.agda: a frugal mutual-information
-- observation on the paired local and mesh carrier. A Landauer-proof operation is refused and any other is an
-- observation; the pairwise mutual information H(X) + H(Y) - H(X,Y) is defined when the joint entropy is at most the
-- sum; an observation on the acting coalgebra is admitted only for a paired carrier, a positive mutual information
-- and no witness deficit, each other case a typed refusal. Each theorem is a LiquidHaskell proof (checked when the
-- cabal library liquid-twins builds); the natural numbers of Lean are Ints, subtracted only where the result is
-- non-negative.
module UMST.UrgeFrugalMi
  ( FrugalLocalState (..)
  , FrugalMeshState (..)
  , FrugalLocalMeshState (..)
  , FrugalLocalMeshCoalgebra (..)
  , FrugalMiObservation (..)
  , FrugalMiRefusal (..)
  , FrugalMiVerdict (..)
  , FrugalMiAdmissibilityConjunct (..)
  , frugalCoalgebraRequiresPaired
  , frugalLocalMeshDeconstruct
  , pairwiseMiBitsNat
  , frugalConjunctAdmits
  , evaluateFrugalMiOperation
  , refuseLandauerProof
  , refuseLandauerKernelFork
  , frugalMiObservationMk
  , observeFrugalMiFromCoalgebra
  , frugalFixtureLocal
  , frugalFixtureMesh
  , frugalFixturePaired
  , frugalFixtureCoalgebra
  , frugalFixtureConjunct
  , frugalMiLandauerProofRefused
  , frugalMiObservationOkWhenNotLandauer
  , pairwiseMiFixturePaired
  , pairwiseMiFixtureZero
  , frugalFixturePairedObservationOk
  , frugalFixtureMeshAbsentRefused
  , frugalFixtureMiZeroRefused
  , frugalFixtureWitnessDeficitRefused
  , frugalFixtureCoalgebraRequiresPaired
  , frugalMiPositiveRefuseNotSilent
  , frugalMiActingCoalgebraNotLandauerProof
  ) where

{-@ data FrugalLocalState = FrugalLocalState {commitHead :: Int, entropyBits :: Int} @-}
data FrugalLocalState = FrugalLocalState {commitHead :: Int, entropyBits :: Int}
  deriving (Eq, Show)

{-@ data FrugalMeshState = FrugalMeshState {replicaSeq :: Int, gossipEntropyBits :: Int} @-}
data FrugalMeshState = FrugalMeshState {replicaSeq :: Int, gossipEntropyBits :: Int}
  deriving (Eq, Show)

{-@ data FrugalLocalMeshState = FrugalLocalMeshState {localState :: FrugalLocalState, meshState :: FrugalMeshState} @-}
data FrugalLocalMeshState = FrugalLocalMeshState {localState :: FrugalLocalState, meshState :: FrugalMeshState}
  deriving (Eq, Show)

data FrugalLocalMeshCoalgebra
  = LocalOnly FrugalLocalState
  | MeshOnly FrugalMeshState
  | Paired FrugalLocalMeshState
  deriving (Eq, Show)

{-@ reflect frugalCoalgebraRequiresPaired @-}
frugalCoalgebraRequiresPaired :: FrugalLocalMeshCoalgebra -> Bool
frugalCoalgebraRequiresPaired (Paired _) = True
frugalCoalgebraRequiresPaired _ = False

{-@ reflect frugalLocalMeshDeconstruct @-}
frugalLocalMeshDeconstruct :: FrugalLocalMeshState -> FrugalLocalMeshCoalgebra
frugalLocalMeshDeconstruct s = Paired s

{-@ data FrugalMiObservation = FrugalMiObservation {requiredBits :: Int, observedBits :: Int} @-}
data FrugalMiObservation = FrugalMiObservation {requiredBits :: Int, observedBits :: Int}
  deriving (Eq, Show)

data FrugalMiRefusal
  = LandauerProofRefused
  | LandauerKernelForkRefused
  | MutualInformationZero
  | MeshAbsentWhenPairedRequired
  | InconsistentEntropies
  | WitnessDeficit Int Int
  deriving (Eq, Show)

data FrugalMiVerdict = ObservationOk | VerdictLandauerProofRefused | Inadmissible
  deriving (Eq, Show)

{-@ reflect pairwiseMiBitsNat @-}
pairwiseMiBitsNat :: Int -> Int -> Int -> Maybe Int
pairwiseMiBitsNat hLocal hMesh jointEntropy =
  if jointEntropy <= hLocal + hMesh then Just (hLocal + hMesh - jointEntropy) else Nothing

{-@ data FrugalMiAdmissibilityConjunct = FrugalMiAdmissibilityConjunct
      {gateOk :: Bool, miPositive :: Bool, excitementPreserves :: Bool} @-}
data FrugalMiAdmissibilityConjunct = FrugalMiAdmissibilityConjunct
  {gateOk :: Bool, miPositive :: Bool, excitementPreserves :: Bool}
  deriving (Eq, Show)

{-@ reflect frugalConjunctAdmits @-}
frugalConjunctAdmits :: FrugalMiAdmissibilityConjunct -> Bool
frugalConjunctAdmits c = gateOk c && miPositive c && excitementPreserves c

{-@ reflect evaluateFrugalMiOperation @-}
evaluateFrugalMiOperation :: Bool -> FrugalMiVerdict
evaluateFrugalMiOperation isLandauerProof = if isLandauerProof then VerdictLandauerProofRefused else ObservationOk

{-@ reflect refuseLandauerProof @-}
refuseLandauerProof :: FrugalMiRefusal
refuseLandauerProof = LandauerProofRefused

{-@ reflect refuseLandauerKernelFork @-}
refuseLandauerKernelFork :: FrugalMiRefusal
refuseLandauerKernelFork = LandauerKernelForkRefused

{-@ reflect frugalMiObservationMk @-}
frugalMiObservationMk :: Int -> Int -> FrugalMiObservation
frugalMiObservationMk required observed = FrugalMiObservation required observed

-- | 'Left' is the observation (Lean's Sum.inl), 'Right' the refusal.
{-@ reflect observeFrugalMiFromCoalgebra @-}
observeFrugalMiFromCoalgebra
  :: FrugalLocalMeshCoalgebra -> Int -> Int -> Int -> Int -> Int -> FrugalMiAdmissibilityConjunct
  -> Either FrugalMiObservation FrugalMiRefusal
observeFrugalMiFromCoalgebra coalgebra hLocal hMesh jointEntropy required observed conjunct =
  if not (frugalConjunctAdmits conjunct)
    then Right InconsistentEntropies
    else
      if not (frugalCoalgebraRequiresPaired coalgebra)
        then Right MeshAbsentWhenPairedRequired
        else case pairwiseMiBitsNat hLocal hMesh jointEntropy of
          Nothing -> Right InconsistentEntropies
          Just mi ->
            if mi == 0
              then Right MutualInformationZero
              else
                if observed < required
                  then Right (WitnessDeficit required observed)
                  else Left (frugalMiObservationMk required observed)

{-@ reflect frugalFixtureLocal @-}
frugalFixtureLocal :: FrugalLocalState
frugalFixtureLocal = FrugalLocalState 7 4

{-@ reflect frugalFixtureMesh @-}
frugalFixtureMesh :: FrugalMeshState
frugalFixtureMesh = FrugalMeshState 3 3

{-@ reflect frugalFixturePaired @-}
frugalFixturePaired :: FrugalLocalMeshState
frugalFixturePaired = FrugalLocalMeshState frugalFixtureLocal frugalFixtureMesh

{-@ reflect frugalFixtureCoalgebra @-}
frugalFixtureCoalgebra :: FrugalLocalMeshCoalgebra
frugalFixtureCoalgebra = frugalLocalMeshDeconstruct frugalFixturePaired

{-@ reflect frugalFixtureConjunct @-}
frugalFixtureConjunct :: FrugalMiAdmissibilityConjunct
frugalFixtureConjunct = FrugalMiAdmissibilityConjunct True True True

{-@ frugalMiLandauerProofRefused :: { evaluateFrugalMiOperation True == VerdictLandauerProofRefused } @-}
frugalMiLandauerProofRefused :: ()
frugalMiLandauerProofRefused = ()

{-@ frugalMiObservationOkWhenNotLandauer :: { evaluateFrugalMiOperation False == ObservationOk } @-}
frugalMiObservationOkWhenNotLandauer :: ()
frugalMiObservationOkWhenNotLandauer = ()

{-@ pairwiseMiFixturePaired :: { pairwiseMiBitsNat 4 3 5 == Just 2 } @-}
pairwiseMiFixturePaired :: ()
pairwiseMiFixturePaired = ()

{-@ pairwiseMiFixtureZero :: { pairwiseMiBitsNat 2 2 4 == Just 0 } @-}
pairwiseMiFixtureZero :: ()
pairwiseMiFixtureZero = ()

{-@ frugalFixturePairedObservationOk
      :: { observeFrugalMiFromCoalgebra frugalFixtureCoalgebra 4 3 5 2 2 frugalFixtureConjunct
             == Left (frugalMiObservationMk 2 2) } @-}
frugalFixturePairedObservationOk :: ()
frugalFixturePairedObservationOk = ()

{-@ frugalFixtureMeshAbsentRefused
      :: { observeFrugalMiFromCoalgebra (LocalOnly frugalFixtureLocal) 4 3 5 2 2 frugalFixtureConjunct
             == Right MeshAbsentWhenPairedRequired } @-}
frugalFixtureMeshAbsentRefused :: ()
frugalFixtureMeshAbsentRefused = ()

{-@ frugalFixtureMiZeroRefused
      :: { observeFrugalMiFromCoalgebra frugalFixtureCoalgebra 2 2 4 2 2 frugalFixtureConjunct
             == Right MutualInformationZero } @-}
frugalFixtureMiZeroRefused :: ()
frugalFixtureMiZeroRefused = ()

{-@ frugalFixtureWitnessDeficitRefused
      :: { observeFrugalMiFromCoalgebra frugalFixtureCoalgebra 4 3 5 3 2 frugalFixtureConjunct
             == Right (WitnessDeficit 3 2) } @-}
frugalFixtureWitnessDeficitRefused :: ()
frugalFixtureWitnessDeficitRefused = ()

{-@ frugalFixtureCoalgebraRequiresPaired :: { frugalCoalgebraRequiresPaired frugalFixtureCoalgebra } @-}
frugalFixtureCoalgebraRequiresPaired :: ()
frugalFixtureCoalgebraRequiresPaired = ()

{-@ frugalMiPositiveRefuseNotSilent :: { evaluateFrugalMiOperation True /= ObservationOk } @-}
frugalMiPositiveRefuseNotSilent :: ()
frugalMiPositiveRefuseNotSilent = ()

{-@ frugalMiActingCoalgebraNotLandauerProof :: { refuseLandauerProof /= LandauerKernelForkRefused } @-}
frugalMiActingCoalgebraNotLandauerProof :: ()
frugalMiActingCoalgebraNotLandauerProof = ()
