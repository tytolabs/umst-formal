-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# LANGUAGE CPP #-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--ple-with-undecided-guards" @-}
-- |
-- Module      : UMST.FFU.Models
-- Description : Unit and foundation-model relations (FFU-L1), LiquidHaskell twin of
--               Lean/FFU/Models.lean, Coq/FFU/Models.v, and Agda/FFU/Models.agda.
--
-- Every theorem below is a LiquidHaskell refinement proof checked SAFE under @liquid-twins@.
module UMST.FFU.Models
  ( elemCand
  , consCand
  , ffu_offline_complete
  , fm_selected_no_worse
  , fm_evidence_return
#ifdef LIQUID_TWINS
  , Selection (..)
  , selectSel
  , EnvContext (..)
  , admissibleUnit
  , allConsumedHaveReturn
  , elemSpine
  , nonEmptyList
#endif
  ) where

import UMST.CoreAdmissibleQ (QNum)
#ifdef LIQUID_TWINS
import UMST.Excitement (Cand (..), Selection (..), candEnergy, foldPick, pickMin, selectSel, taggedOf)
import UMST.Origin (EnvContext (..))
import UMST.FFU.Unit
  ( EvidenceRecord
  , FrugalUnit (..)
  , SpineId (..)
  , admissibleUnit
  , allConsumedHaveReturn
  , elemSpine
  , nonEmptyList
  , unit_step_descends
  )
#else
import UMST.Excitement (Cand (..), candEnergy, foldPick, pickMin, taggedOf)
import UMST.FFU.Unit
  ( EvidenceRecord
  , FrugalUnit (..)
  , SpineId (..)
  , unit_step_descends
  )
#endif

{-@ reflect elemCand @-}
elemCand :: Cand s -> [Cand s] -> Bool
elemCand _ [] = False
elemCand c (x : xs) = if cid c == cid x && candEqHint c x then True else elemCand c xs

{-@ reflect candEqHint @-}
candEqHint :: Cand s -> Cand s -> Bool
candEqHint a b = ledger a == ledger b && evidenceTagged a == evidenceTagged b

-- | ffu.ffu_offline_complete: a unit with an empty priors registry still descends on selection.
{-@ ffu_offline_complete
      :: energy:(s -> QNum)
      -> u:{FrugalUnit s | ctxPriors (unitCtx u) == []}
      -> cands:[Cand s]
      -> c:{Cand s | selectSel energy (unitState u) cands == Selected c}
      -> { candEnergy energy c < energy (unitState u) } @-}
ffu_offline_complete :: (s -> QNum) -> FrugalUnit s -> [Cand s] -> Cand s -> ()
ffu_offline_complete = unit_step_descends

{-@ pickMin_le_acc
      :: energy:(s -> QNum)
      -> a:Cand s
      -> x:Cand s
      -> m:{Cand s | pickMin energy (Just a) x == Just m}
      -> { candEnergy energy m <= candEnergy energy a } @-}
pickMin_le_acc :: (s -> QNum) -> Cand s -> Cand s -> Cand s -> ()
pickMin_le_acc energy a x _
  | candEnergy energy x < candEnergy energy a = ()
  | candEnergy energy a < candEnergy energy x = ()
  | cid x < cid a                             = ()
  | otherwise                                 = ()

{-@ foldPick_le_acc
      :: energy:(s -> QNum)
      -> xs:[Cand s]
      -> a:Cand s
      -> m:{Cand s | foldPick energy (Just a) xs == Just m}
      -> { candEnergy energy m <= candEnergy energy a } @-}
foldPick_le_acc :: (s -> QNum) -> [Cand s] -> Cand s -> Cand s -> ()
foldPick_le_acc _ [] _ _ = ()
foldPick_le_acc energy (x : xs) a m =
  case pickMin energy (Just a) x of
    Nothing -> ()
    Just b  ->
      let _ = pickMin_le_acc energy a x b
      in foldPick_le_acc energy xs b m

{-@ reflect consCand @-}
consCand :: Cand s -> [Cand s] -> [Cand s]
consCand x xs = x : xs

-- | ffu.fm_selected_no_worse: if selection over @consCand x rest@ chooses @c@, then @c@ is no worse than
-- the evidence-tagged candidate @x@.
{-@ fm_selected_no_worse
      :: energy:(s -> QNum)
      -> src:s
      -> x:{Cand s | evidenceTagged x}
      -> rest:[Cand s]
      -> c:{Cand s | selectSel energy src (consCand x rest) == Selected c}
      -> { candEnergy energy c <= candEnergy energy x } @-}
fm_selected_no_worse :: (s -> QNum) -> s -> Cand s -> [Cand s] -> Cand s -> ()
fm_selected_no_worse energy src x rest _ =
  case foldPick energy (Just x) (taggedOf rest) of
    Nothing -> ()
    Just best ->
      if candEnergy energy best < energy src
        then foldPick_le_acc energy (taggedOf rest) x best
        else ()

{-@ allConsumed_forecast
      :: ret:(SpineId -> [EvidenceRecord])
      -> ss:{[SpineId] | elemSpine SpForecast ss && allConsumedHaveReturn ret ss}
      -> { nonEmptyList (ret SpForecast) } @-}
allConsumed_forecast :: (SpineId -> [EvidenceRecord]) -> [SpineId] -> ()
allConsumed_forecast _ [] = ()
allConsumed_forecast ret (x : xs)
  | x == SpForecast = ()
  | otherwise       = allConsumed_forecast ret xs

-- | ffu.fm_evidence_return: an admissible unit consuming SpForecast returns non-empty evidence.
{-@ fm_evidence_return
      :: u:{FrugalUnit s | elemSpine SpForecast (unitConsumed u) && admissibleUnit u}
      -> { nonEmptyList (unitReturn u SpForecast) } @-}
fm_evidence_return :: FrugalUnit s -> ()
fm_evidence_return u = allConsumed_forecast (unitReturn u) (unitConsumed u)
