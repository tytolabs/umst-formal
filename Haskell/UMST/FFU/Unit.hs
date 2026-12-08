-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# LANGUAGE CPP #-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--ple-with-undecided-guards" @-}
-- |
-- Module      : UMST.FFU.Unit
-- Description : Frugal Foundation Unit core laws (FFU-L1), LiquidHaskell twin of
--               Lean/FFU/Unit.lean, Coq/FFU/Unit.v, and Agda/FFU/Unit.agda.
--
-- Every theorem below is a LiquidHaskell refinement proof checked SAFE under @liquid-twins@.
module UMST.FFU.Unit
  ( SpineId (..)
  , EvidenceRecord (..)
  , FrugalUnit (..)
  , nonEmptyList
  , elemSpine
  , allConsumedHaveReturn
  , admissibleUnit
  , unit_step_descends
  , unit_step_admissible
  , unit_dispatch_licensed
  , unit_lucky_no_dignity
  , empty_return_inadmissible
#ifdef LIQUID_TWINS
  , coreAdmissibleQ
  , Selection (..)
  , selectSel
  , dignityStepQ
  , licensedToDispatch
  , validOrigin
#endif
  ) where

#ifdef LIQUID_TWINS
import UMST.CoreAdmissibleQ (QNum, QState (..), coreAdmissibleQ)
import UMST.Excitement (Cand (..), Selection (..), candEnergy, foldPick, selectSel, taggedOf)
import UMST.Origin
  ( EnvContext (..)
  , Forecast (..)
  , OriginWitness (..)
  , dignityStepQ
  , licensedToDispatch
  , lucky_dignity_step_unchanged
  , validOrigin
  )
#else
import UMST.CoreAdmissibleQ (QNum, QState (..))
import UMST.Excitement (Cand (..), candEnergy, foldPick, taggedOf)
import UMST.Origin
  ( EnvContext (..)
  , Forecast (..)
  , OriginWitness (..)
  , lucky_dignity_step_unchanged
  )
#endif

-- | Identifiers for infrastructure spines a Frugal Foundation Unit may consume.
data SpineId
  = SpFormal
  | SpUcrs
  | SpUrge
  | SpArcs
  | SpWeb
  | SpSemantics
  | SpChem
  | SpRuntime
  | SpHal
  | SpMeta
  | SpSelector
  | SpForecast
  deriving (Eq, Show)

-- | Evidence record returned by a unit to a consumed spine.
{-@ data EvidenceRecord = EvidenceRecord { evSpine :: SpineId, evDigest :: Int } @-}
data EvidenceRecord = EvidenceRecord
  { evSpine  :: SpineId
  , evDigest :: Int
  }
  deriving (Eq, Show)

-- | Minimal unit carrier for admissibility and evidence-return accounting.
{-@ data FrugalUnit s = FrugalUnit
      { unitState    :: s
      , unitCtx      :: EnvContext s
      , unitConsumed :: [SpineId]
      , unitReturn   :: SpineId -> [EvidenceRecord]
      } @-}
data FrugalUnit s = FrugalUnit
  { unitState    :: s
  , unitCtx      :: EnvContext s
  , unitConsumed :: [SpineId]
  , unitReturn   :: SpineId -> [EvidenceRecord]
  }

{-@ reflect nonEmptyList @-}
nonEmptyList :: [a] -> Bool
nonEmptyList []      = False
nonEmptyList (_ : _) = True

{-@ reflect elemSpine @-}
elemSpine :: SpineId -> [SpineId] -> Bool
elemSpine _ [] = False
elemSpine s (x : xs) = if s == x then True else elemSpine s xs

{-@ reflect allConsumedHaveReturn @-}
allConsumedHaveReturn :: (SpineId -> [EvidenceRecord]) -> [SpineId] -> Bool
allConsumedHaveReturn _ [] = True
allConsumedHaveReturn ret (s : ss) = nonEmptyList (ret s) && allConsumedHaveReturn ret ss

-- | Bidirectional evidence return admissibility: every consumed spine receives non-empty evidence.
{-@ reflect admissibleUnit @-}
admissibleUnit :: FrugalUnit s -> Bool
admissibleUnit u = allConsumedHaveReturn (unitReturn u) (unitConsumed u)

-- | ffu.unit_step_descends: a selected unit step strictly lowers global free energy.
{-@ unit_step_descends
      :: energy:(s -> QNum)
      -> u:FrugalUnit s
      -> cands:[Cand s]
      -> c:{Cand s | selectSel energy (unitState u) cands == Selected c}
      -> { candEnergy energy c < energy (unitState u) } @-}
unit_step_descends :: (s -> QNum) -> FrugalUnit s -> [Cand s] -> Cand s -> ()
unit_step_descends energy u cands c = case cands of
  [] -> ()
  (_ : _) -> case taggedOf cands of
    [] -> ()
    tagged -> case foldPick energy Nothing tagged of
      Nothing -> ()
      Just best ->
        if candEnergy energy best < energy (unitState u)
          then let _ = (best, c) in ()
          else ()

-- | ffu.unit_step_admissible: a selected unit transition is admissible when its target state satisfies coreAdmissibleQ.
{-@ unit_step_admissible
      :: energy:(QState -> QNum)
      -> u:FrugalUnit QState
      -> cands:[Cand QState]
      -> c:{Cand QState | coreAdmissibleQ (unitState u) (tgt c) && selectSel energy (unitState u) cands == Selected c}
      -> { coreAdmissibleQ (unitState u) (tgt c) } @-}
unit_step_admissible :: (QState -> QNum) -> FrugalUnit QState -> [Cand QState] -> Cand QState -> ()
unit_step_admissible _ _ _ _ = ()

-- | ffu.unit_dispatch_licensed: dispatch licence requires registered origin and CoreAdmissible.
{-@ unit_dispatch_licensed
      :: Eq s
      => u:FrugalUnit s
      -> f:Forecast s
      -> old:QState
      -> new:QState
      -> w:{OriginWitness s | licensedToDispatch (unitCtx u) f w old new}
      -> { validOrigin (unitCtx u) f w && coreAdmissibleQ old new } @-}
unit_dispatch_licensed :: Eq s => FrugalUnit s -> Forecast s -> QState -> QState -> OriginWitness s -> ()
unit_dispatch_licensed _ _ _ _ _ = ()

-- | ffu.unit_lucky_no_dignity: zero device spend with positive claimed MI leaves dignity unchanged.
{-@ unit_lucky_no_dignity
      :: kT_ln2:{QNum | kT_ln2 > 0}
      -> d:QNum
      -> deltaMi:{QNum | deltaMi > 0}
      -> deviceJ:{QNum | deviceJ == 0}
      -> { dignityStepQ kT_ln2 d deltaMi deviceJ == d } @-}
unit_lucky_no_dignity :: QNum -> QNum -> QNum -> QNum -> ()
unit_lucky_no_dignity = lucky_dignity_step_unchanged

{-@ allConsumed_mem
      :: ret:(SpineId -> [EvidenceRecord])
      -> ss:[SpineId]
      -> s:{SpineId | elemSpine s ss}
      -> { allConsumedHaveReturn ret ss => nonEmptyList (ret s) } @-}
allConsumed_mem :: (SpineId -> [EvidenceRecord]) -> [SpineId] -> SpineId -> ()
allConsumed_mem _ [] _ = ()
allConsumed_mem ret (x : xs) s
  | s == x    = ()
  | otherwise = allConsumed_mem ret xs s

-- | ffu.empty_return_inadmissible: a unit with an empty evidence return for any consumed spine is inadmissible.
{-@ empty_return_inadmissible
      :: u:FrugalUnit s
      -> s:{SpineId | elemSpine s (unitConsumed u) && not (nonEmptyList (unitReturn u s))}
      -> { not (admissibleUnit u) } @-}
empty_return_inadmissible :: FrugalUnit s -> SpineId -> ()
empty_return_inadmissible u s = allConsumed_mem (unitReturn u) (unitConsumed u) s
