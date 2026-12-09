-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | HomogenisationBounds (FORMAL-HOMOGENISATION-HILL-BOUNDS):
-- LiquidHaskell refinement twin of Lean/HomogenisationBounds.lean,
-- Coq/HomogenisationBounds.v, and Agda/HomogenisationBounds.agda.

module HomogenisationBounds
  ( hillDeltaMass
  , hillStepAdmissible
  , voigtMean
  , reussDenom
  , reussMean
  , reussLeVoigt
  , hillBoundsBracket
  , hillEffectivePassiveSecondLaw
  ) where

import UMST.CoreAdmissibleQ (QNum, QState (..), coreAdmissibleQ, deltaMassQ, ratQ)

{-@ reflect hillDeltaMass @-}
hillDeltaMass :: QNum
hillDeltaMass = deltaMassQ

{-@ reflect hillStepAdmissible @-}
hillStepAdmissible :: QState -> QState -> Bool
hillStepAdmissible = coreAdmissibleQ

{-@ reflect voigtMean @-}
voigtMean :: QNum -> QNum -> QNum -> QNum -> QNum
voigtMean f1 f2 e1 e2 = f1 * e1 + f2 * e2

{-@ reflect reussDenom @-}
reussDenom :: QNum -> QNum -> QNum -> QNum -> QNum
reussDenom f1 f2 e1 e2 = f1 * e2 + f2 * e1

{-@ reflect reussMean @-}
{-@ reussMean
      :: f1:QNum -> f2:QNum -> e1:QNum
      -> e2:{ QNum | reussDenom f1 f2 e1 e2 > 0 }
      -> QNum @-}
reussMean :: QNum -> QNum -> QNum -> QNum -> QNum
reussMean f1 f2 e1 e2 = (e1 * e2) / reussDenom f1 f2 e1 e2

{-@ sqNonneg :: x:QNum -> { v:QNum | v == x * x && v >= 0 } @-}
sqNonneg :: QNum -> QNum
sqNonneg x = x * x

{-@ reussLeVoigt
      :: f1:{ QNum | f1 >= 0 }
      -> f2:{ QNum | f2 >= 0 && f1 + f2 == 1 }
      -> e1:{ QNum | e1 > 0 }
      -> e2:{ QNum | e2 > 0 && reussDenom f1 f2 e1 e2 > 0 }
      -> { v:() | reussMean f1 f2 e1 e2 <= voigtMean f1 f2 e1 e2
               && reussMean f1 f2 e1 e2 > 0 } @-}
reussLeVoigt :: QNum -> QNum -> QNum -> QNum -> ()
reussLeVoigt _ _ e1 e2 =
  let _ = sqNonneg (e1 - e2)
  in ()

{-@ hillBoundsBracket
      :: f1:{ QNum | f1 >= 0 }
      -> f2:{ QNum | f2 >= 0 && f1 + f2 == 1 }
      -> e1:{ QNum | e1 > 0 }
      -> e2:{ QNum | e2 > 0 && reussDenom f1 f2 e1 e2 > 0 }
      -> eEff:{ QNum | reussMean f1 f2 e1 e2 <= eEff
                    && eEff <= voigtMean f1 f2 e1 e2 }
      -> { v:() | eEff > 0
               && reussMean f1 f2 e1 e2 <= voigtMean f1 f2 e1 e2 } @-}
hillBoundsBracket :: QNum -> QNum -> QNum -> QNum -> QNum -> ()
hillBoundsBracket f1 f2 e1 e2 _ = reussLeVoigt f1 f2 e1 e2

{-@ hillEffectivePassiveSecondLaw
      :: f1:{ QNum | f1 >= 0 }
      -> f2:{ QNum | f2 >= 0 && f1 + f2 == 1 }
      -> e1:{ QNum | e1 > 0 }
      -> e2:{ QNum | e2 > 0 && reussDenom f1 f2 e1 e2 > 0 }
      -> eEff:{ QNum | reussMean f1 f2 e1 e2 <= eEff
                    && eEff <= voigtMean f1 f2 e1 e2 }
      -> diss:{ QNum | diss >= 0 }
      -> old:QState
      -> new:QState
      -> { _ : () | qDensity new - qDensity old <= hillDeltaMass
                 && qDensity old - qDensity new <= hillDeltaMass }
      -> { _ : () | (qFreeEnergy new - qFreeEnergy old) + diss <= ratQ 0 }
      -> { v:() | eEff > 0 && hillStepAdmissible old new } @-}
hillEffectivePassiveSecondLaw
  :: QNum -> QNum -> QNum -> QNum -> QNum -> QNum
  -> QState -> QState -> () -> () -> ()
hillEffectivePassiveSecondLaw f1 f2 e1 e2 _ _ _ _ _ _ =
  reussLeVoigt f1 f2 e1 e2
