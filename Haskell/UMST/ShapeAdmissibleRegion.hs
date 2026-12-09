-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--ple-with-undecided-guards" @-}

-- | ShapeAdmissibleRegion (FORMAL-SHAPE-ADMISSIBLE-REGION):
-- LiquidHaskell refinement twin of Lean/ShapeAdmissibleRegion.lean,
-- Coq/ShapeAdmissibleRegion.v, and Agda/ShapeAdmissibleRegion.agda.

module UMST.ShapeAdmissibleRegion
  ( shapeDeltaMass
  , shapeStepAdmissible
  , secondLawResidual
  , inFRepSolid
  , frepIntersect
  , frepUnion
  , residualSublevelAdmissible
  , passiveResidualSecondLaw
  , frepIntersectIffConjunction
  , frepUnionIffDisjunction
  , sdfLipschitzAndBoundary
  ) where

import UMST.CoreAdmissibleQ (QNum, QState (..), coreAdmissibleQ, deltaMassQ, ratQ, ratQ_zero)

{-@ reflect shapeDeltaMass @-}
shapeDeltaMass :: QNum
shapeDeltaMass = deltaMassQ

{-@ reflect shapeStepAdmissible @-}
shapeStepAdmissible :: QState -> QState -> Bool
shapeStepAdmissible = coreAdmissibleQ

{-@ reflect secondLawResidual @-}
secondLawResidual :: QNum -> QNum -> QNum -> QNum
secondLawResidual dF wIn kBTI = dF - wIn - kBTI

{-@ reflect inFRepSolid @-}
inFRepSolid :: QNum -> Bool
inFRepSolid r = r <= ratQ 0

{-@ reflect frepIntersect @-}
frepIntersect :: QNum -> QNum -> QNum
frepIntersect r1 r2
  | r1 >= r2  = r1
  | otherwise = r2

{-@ reflect frepUnion @-}
frepUnion :: QNum -> QNum -> QNum
frepUnion r1 r2
  | r1 <= r2  = r1
  | otherwise = r2

-- | 1. shape.residual_sublevel_admissible
{-@ residualSublevelAdmissible
      :: dF:QNum -> wIn:QNum -> kBTI:QNum
      -> { v:() | inFRepSolid (secondLawResidual dF wIn kBTI) <=> dF <= wIn + kBTI } @-}
residualSublevelAdmissible :: QNum -> QNum -> QNum -> ()
residualSublevelAdmissible _ _ _ = ratQ_zero

{-@ passiveResidualSecondLaw
      :: old:QState
      -> new:QState
      -> { _ : () | qDensity new - qDensity old <= shapeDeltaMass
                 && qDensity old - qDensity new <= shapeDeltaMass }
      -> { _ : () | inFRepSolid (secondLawResidual (qFreeEnergy new - qFreeEnergy old) (ratQ 0) (ratQ 0)) }
      -> { shapeStepAdmissible old new } @-}
passiveResidualSecondLaw :: QState -> QState -> () -> () -> ()
passiveResidualSecondLaw old new _ _ =
  residualSublevelAdmissible (qFreeEnergy new - qFreeEnergy old) (ratQ 0) (ratQ 0)

-- | 2. shape.frep_intersect_iff_conjunction
{-@ frepIntersectIffConjunction
      :: r1:QNum -> r2:QNum
      -> { v:() | inFRepSolid (frepIntersect r1 r2) <=> (inFRepSolid r1 && inFRepSolid r2) } @-}
frepIntersectIffConjunction :: QNum -> QNum -> ()
frepIntersectIffConjunction r1 r2
  | r1 >= r2  = ratQ_zero
  | otherwise = ratQ_zero

-- | 3. shape.frep_union_iff_disjunction
{-@ frepUnionIffDisjunction
      :: r1:QNum -> r2:QNum
      -> { v:() | inFRepSolid (frepUnion r1 r2) <=> (inFRepSolid r1 || inFRepSolid r2) } @-}
frepUnionIffDisjunction :: QNum -> QNum -> ()
frepUnionIffDisjunction r1 r2
  | r1 <= r2  = ratQ_zero
  | otherwise = ratQ_zero

-- | 4. shape.sdf_lipschitz_and_boundary: 1-Lipschitz step preservation + boundary zero check.
{-@ sdfLipschitzAndBoundary
      :: sdfX:QNum
      -> sdfY:QNum
      -> distXY:QNum
      -> { _ : () | sdfY - sdfX <= distXY && sdfX - sdfY <= distXY }
      -> { _ : () | sdfX + distXY <= ratQ 0 }
      -> { v:() | inFRepSolid sdfY } @-}
sdfLipschitzAndBoundary :: QNum -> QNum -> QNum -> () -> () -> ()
sdfLipschitzAndBoundary _ _ _ _ _ = ratQ_zero
