-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- Twin of Lean/UnfoldLaxDiscretisation.lean, Coq/UnfoldLaxDiscretisation.v and
-- Agda/UnfoldLaxDiscretisation.agda over exact rationals, as LiquidHaskell proofs
-- (checked SAFE when the cabal library liquid-twins builds).
module UnfoldLaxDiscretisation
  ( DiscretisationGrade (..)
  , absQ
  , honestGrade
  , composeGrade
  , addGrade
  , lax_compose_assoc
  , lax_grade_honest_compose
  , lax_defect_bound
  , refinement_commutes_within_tolerance
  , discretised_selection_descends
  , event_ledger_order_free
  ) where

import Data.Ratio (Ratio)

{-@ embed Ratio * as real @-}

{-@ data DiscretisationGrade = DiscretisationGrade
  { approxErr      :: Rational
  , landauerFloor  :: Rational
  , measuredEnergy :: Rational
  , infoBits       :: Rational
  } @-}
data DiscretisationGrade = DiscretisationGrade
  { approxErr      :: Rational
  , landauerFloor  :: Rational
  , measuredEnergy :: Rational
  , infoBits       :: Rational
  } deriving (Eq, Show)

{-@ predicate HonestGrade G =
      0 <= approxErr G
      && 0 <= landauerFloor G
      && 0 <= infoBits G
      && landauerFloor G <= measuredEnergy G @-}

{-@ predicate AbsLe X E = (0 <= X => X <= E) && (X < 0 => 0 - X <= E) @-}

absQ :: Rational -> Rational
absQ x = if x < 0 then negate x else x

honestGrade :: DiscretisationGrade -> Bool
honestGrade g =
  0 <= approxErr g
    && 0 <= landauerFloor g
    && 0 <= infoBits g
    && landauerFloor g <= measuredEnergy g

{-@ reflect composeGrade @-}
composeGrade :: DiscretisationGrade -> DiscretisationGrade -> Rational -> DiscretisationGrade
composeGrade g1 g2 defect = DiscretisationGrade
  { approxErr      = approxErr g1 + approxErr g2 + defect
  , landauerFloor  = landauerFloor g1 + landauerFloor g2
  , measuredEnergy = measuredEnergy g1 + measuredEnergy g2
  , infoBits       = infoBits g1 + infoBits g2
  }

{-@ reflect addGrade @-}
addGrade :: DiscretisationGrade -> DiscretisationGrade -> DiscretisationGrade
addGrade g1 g2 = DiscretisationGrade
  { approxErr      = approxErr g1 + approxErr g2
  , landauerFloor  = landauerFloor g1 + landauerFloor g2
  , measuredEnergy = measuredEnergy g1 + measuredEnergy g2
  , infoBits       = infoBits g1 + infoBits g2
  }

{-@ lax_compose_assoc :: g1:DiscretisationGrade -> g2:DiscretisationGrade -> g3:DiscretisationGrade
      -> d1:Rational -> d2:Rational
      -> { composeGrade (composeGrade g1 g2 d1) g3 d2 == composeGrade g1 (composeGrade g2 g3 d2) d1 } @-}
lax_compose_assoc
  :: DiscretisationGrade -> DiscretisationGrade -> DiscretisationGrade
  -> Ratio Integer -> Ratio Integer -> ()
lax_compose_assoc _ _ _ _ _ = ()

{-@ lax_grade_honest_compose :: g1:DiscretisationGrade -> g2:DiscretisationGrade -> d:Rational
      -> { HonestGrade g1 && HonestGrade g2 && 0 <= d => HonestGrade (composeGrade g1 g2 d) } @-}
lax_grade_honest_compose
  :: DiscretisationGrade -> DiscretisationGrade -> Ratio Integer -> ()
lax_grade_honest_compose _ _ _ = ()

{-@ lax_defect_bound :: g1:DiscretisationGrade -> g2:DiscretisationGrade
      -> d:Rational -> tol1:Rational -> tol2:Rational -> tolD:Rational
      -> { approxErr g1 <= tol1 && approxErr g2 <= tol2 && d <= tolD
           => approxErr (composeGrade g1 g2 d) <= tol1 + tol2 + tolD } @-}
lax_defect_bound
  :: DiscretisationGrade -> DiscretisationGrade
  -> Ratio Integer -> Ratio Integer -> Ratio Integer -> Ratio Integer -> ()
lax_defect_bound _ _ _ _ _ _ = ()

{-@ refinement_commutes_within_tolerance :: yTrue:Rational -> yH:Rational -> yHalf:Rational
      -> epsH:Rational -> epsHalf:Rational
      -> { AbsLe (yH - yTrue) epsH && AbsLe (yHalf - yTrue) epsHalf
           => AbsLe (yH - yHalf) (epsH + epsHalf) } @-}
refinement_commutes_within_tolerance
  :: Ratio Integer -> Ratio Integer -> Ratio Integer -> Ratio Integer -> Ratio Integer -> ()
refinement_commutes_within_tolerance _ _ _ _ _ = ()

{-@ discretised_selection_descends :: fSrc:Rational -> fTgt:Rational -> g:DiscretisationGrade
      -> { HonestGrade g && fTgt + measuredEnergy g + approxErr g < fSrc
           => fTgt < fSrc } @-}
discretised_selection_descends :: Ratio Integer -> Ratio Integer -> DiscretisationGrade -> ()
discretised_selection_descends _ _ _ = ()

{-@ event_ledger_order_free :: g1:DiscretisationGrade -> g2:DiscretisationGrade
      -> { addGrade g1 g2 == addGrade g2 g1 } @-}
event_ledger_order_free :: DiscretisationGrade -> DiscretisationGrade -> ()
event_ledger_order_free _ _ = ()
