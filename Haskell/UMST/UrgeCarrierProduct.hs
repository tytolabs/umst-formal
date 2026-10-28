-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# LANGUAGE CPP #-}
{-# LANGUAGE PackageImports #-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- Twin of Lean/Urge/CarrierProduct.lean, Coq/UrgeCarrierProduct.v and Agda/UrgeCarrierProduct.agda: the repository
-- history carrier is the product of five factors (the UMST history snapshot, the ucrs stamp, the SDF/FRep digest,
-- the exact rational algorithm slot and the invariant witness); its projections round-trip the constructor, a stamp
-- extended along a transition keeps its ucrs sequence, and recovery on a carrier head is the selection of
-- UMST.Excitement. Each theorem is a LiquidHaskell proof (checked when the cabal library liquid-twins builds). The
-- history records come from the main library by a package-qualified import when liquid-twins builds (LIQUID_TWINS), so
-- the plugin checks this module alone.
-- The invariant witness's proposition field (a Prop in Lean, Coq and Agda) is carried as its decided value.
module UMST.UrgeCarrierProduct
  ( StampTier (..)
  , UcrsStamp (..)
  , wallOnlyStamp
  , wallPlusSeqStamp
  , SdfFRep (..)
  , ExactAlg (..)
  , InvariantWitness (..)
  , satisfiedWitness
  , rejectedWitness
  , HistoryCarrier (..)
  , umstProj
  , stampProj
  , sdfFRepProj
  , exactAlgProj
  , witnessProj
  , carrierMk
  , carrierWellFormed
  , extendStamp
  , carrierAlongTransition
  , carrierSelect
  , carrierRecovery
  , carrierMk_umstProj
  , carrierMk_stampProj
  , carrierMk_sdfFRepProj
  , carrierMk_exactAlgProj
  , carrierMk_witnessProj
  , extendStamp_preserves_seq
  ) where

import Data.Ratio (Ratio)
#ifdef LIQUID_TWINS
import "umst-formal" UMST.Concrete (ThermodynamicState)
import "umst-formal" UMST.UrgeAdmitKleisli (HistorySnapshot (..), HistoryTransition, postSnapshot)
#else
import UMST.Concrete (ThermodynamicState)
import UMST.UrgeAdmitKleisli (HistorySnapshot (..), HistoryTransition, postSnapshot)
#endif
import UMST.Excitement (Cand, Residue, select)
import UMST.Web (rat)

{-@ embed Ratio * as real @-}

-- | The ucrs stamp tier: wall only, or wall with a ucrs sequence.
data StampTier = WallOnly | WallPlusSeq
  deriving (Eq, Show)

-- | A ucrs observation stamp: the wall chronology and the optional ucrs sequence.
{-@ data UcrsStamp = UcrsStamp {observedAtWall :: Int, ucrsSeq :: Maybe Int, tier :: StampTier} @-}
data UcrsStamp = UcrsStamp {observedAtWall :: Int, ucrsSeq :: Maybe Int, tier :: StampTier}
  deriving (Eq, Show)

{-@ reflect wallOnlyStamp @-}
wallOnlyStamp :: Int -> UcrsStamp
wallOnlyStamp wall = UcrsStamp wall Nothing WallOnly

{-@ reflect wallPlusSeqStamp @-}
wallPlusSeqStamp :: Int -> Int -> UcrsStamp
wallPlusSeqStamp wall s = UcrsStamp wall (Just s) WallPlusSeq

-- | The SDF canonical digest and the FRep grain.
{-@ data SdfFRep = SdfFRep {canonicalDigest :: Int, frepGrain :: Int} @-}
data SdfFRep = SdfFRep {canonicalDigest :: Int, frepGrain :: Int}
  deriving (Eq, Show)

-- | The exact rational algorithm slot.
{-@ data ExactAlg = ExactAlg {value :: Rational, opTag :: Int} @-}
data ExactAlg = ExactAlg {value :: Ratio Integer, opTag :: Int}
  deriving (Eq, Show)

-- | The invariant witness bundle.
{-@ data InvariantWitness = InvariantWitness {satisfied :: Bool, marginH :: Rational, witnessHolds :: Bool} @-}
data InvariantWitness = InvariantWitness {satisfied :: Bool, marginH :: Rational, witnessHolds :: Bool}
  deriving (Eq, Show)

{-@ reflect satisfiedWitness @-}
satisfiedWitness :: InvariantWitness
satisfiedWitness = InvariantWitness True (rat 0) True

{-@ reflect rejectedWitness @-}
rejectedWitness :: InvariantWitness
rejectedWitness = InvariantWitness False (rat 0) False

-- | The history carrier: the product of five factors.
{-@ data HistoryCarrier = HistoryCarrier
      {umst :: HistorySnapshot, stamp :: UcrsStamp, sdfFRep :: SdfFRep, exactAlg :: ExactAlg, witness :: InvariantWitness} @-}
data HistoryCarrier = HistoryCarrier
  {umst :: HistorySnapshot, stamp :: UcrsStamp, sdfFRep :: SdfFRep, exactAlg :: ExactAlg, witness :: InvariantWitness}

{-@ reflect umstProj @-}
umstProj :: HistoryCarrier -> HistorySnapshot
umstProj c = umst c

{-@ reflect stampProj @-}
stampProj :: HistoryCarrier -> UcrsStamp
stampProj c = stamp c

{-@ reflect sdfFRepProj @-}
sdfFRepProj :: HistoryCarrier -> SdfFRep
sdfFRepProj c = sdfFRep c

{-@ reflect exactAlgProj @-}
exactAlgProj :: HistoryCarrier -> ExactAlg
exactAlgProj c = exactAlg c

{-@ reflect witnessProj @-}
witnessProj :: HistoryCarrier -> InvariantWitness
witnessProj c = witness c

{-@ reflect carrierMk @-}
carrierMk :: HistorySnapshot -> UcrsStamp -> SdfFRep -> ExactAlg -> InvariantWitness -> HistoryCarrier
carrierMk h s d a w = HistoryCarrier h s d a w

-- | A carrier is well formed when its stamp carries a wall time and its witness margin is non-negative.
{-@ reflect carrierWellFormed @-}
carrierWellFormed :: HistoryCarrier -> Bool
carrierWellFormed c = 0 < observedAtWall (stamp c) && rat 0 <= marginH (witness c)

-- | The append-only extension of a stamp along a history transition.
{-@ reflect extendStamp @-}
extendStamp :: UcrsStamp -> Int -> UcrsStamp
extendStamp prior postWall = case ucrsSeq prior of
  Nothing -> wallOnlyStamp postWall
  Just s -> wallPlusSeqStamp postWall s

-- | The carrier along a history transition: the post snapshot and the extended stamp. Lean also takes the alignment of
-- the prior carrier's commit with the transition's prior snapshot as a hypothesis, which constrains no field.
carrierAlongTransition :: HistoryTransition -> HistoryCarrier -> Int -> HistoryCarrier
carrierAlongTransition t prior postWall =
  HistoryCarrier (postSnapshot t) (extendStamp (stamp prior) postWall) (sdfFRep prior) (exactAlg prior) (witness prior)

-- | Recovery on a carrier head is the selection of Excitement, with no second argmin.
carrierSelect :: (ThermodynamicState -> Rational) -> ThermodynamicState -> [Cand ThermodynamicState] -> Either (Cand ThermodynamicState) Residue
carrierSelect energy hd cands = select energy hd cands

carrierRecovery :: (ThermodynamicState -> Rational) -> ThermodynamicState -> [Cand ThermodynamicState] -> Either (Cand ThermodynamicState) Residue
carrierRecovery energy hd successors = carrierSelect energy hd successors

{-@ carrierMk_umstProj
      :: h:HistorySnapshot -> s:UcrsStamp -> d:SdfFRep -> a:ExactAlg -> w:InvariantWitness
      -> { umstProj (carrierMk h s d a w) == h } @-}
carrierMk_umstProj :: HistorySnapshot -> UcrsStamp -> SdfFRep -> ExactAlg -> InvariantWitness -> ()
carrierMk_umstProj _ _ _ _ _ = ()

{-@ carrierMk_stampProj
      :: h:HistorySnapshot -> s:UcrsStamp -> d:SdfFRep -> a:ExactAlg -> w:InvariantWitness
      -> { stampProj (carrierMk h s d a w) == s } @-}
carrierMk_stampProj :: HistorySnapshot -> UcrsStamp -> SdfFRep -> ExactAlg -> InvariantWitness -> ()
carrierMk_stampProj _ _ _ _ _ = ()

{-@ carrierMk_sdfFRepProj
      :: h:HistorySnapshot -> s:UcrsStamp -> d:SdfFRep -> a:ExactAlg -> w:InvariantWitness
      -> { sdfFRepProj (carrierMk h s d a w) == d } @-}
carrierMk_sdfFRepProj :: HistorySnapshot -> UcrsStamp -> SdfFRep -> ExactAlg -> InvariantWitness -> ()
carrierMk_sdfFRepProj _ _ _ _ _ = ()

{-@ carrierMk_exactAlgProj
      :: h:HistorySnapshot -> s:UcrsStamp -> d:SdfFRep -> a:ExactAlg -> w:InvariantWitness
      -> { exactAlgProj (carrierMk h s d a w) == a } @-}
carrierMk_exactAlgProj :: HistorySnapshot -> UcrsStamp -> SdfFRep -> ExactAlg -> InvariantWitness -> ()
carrierMk_exactAlgProj _ _ _ _ _ = ()

{-@ carrierMk_witnessProj
      :: h:HistorySnapshot -> s:UcrsStamp -> d:SdfFRep -> a:ExactAlg -> w:InvariantWitness
      -> { witnessProj (carrierMk h s d a w) == w } @-}
carrierMk_witnessProj :: HistorySnapshot -> UcrsStamp -> SdfFRep -> ExactAlg -> InvariantWitness -> ()
carrierMk_witnessProj _ _ _ _ _ = ()

{-@ extendStamp_preserves_seq :: prior:UcrsStamp -> postWall:Int -> { ucrsSeq (extendStamp prior postWall) == ucrsSeq prior } @-}
extendStamp_preserves_seq :: UcrsStamp -> Int -> ()
extendStamp_preserves_seq (UcrsStamp _ Nothing _) _ = ()
extendStamp_preserves_seq (UcrsStamp _ (Just _) _) _ = ()
