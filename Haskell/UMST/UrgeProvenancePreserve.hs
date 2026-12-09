-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: MIT
{-# LANGUAGE CPP #-}
{-# LANGUAGE PackageImports #-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- Provenance preserved by admissible history moves; twin of Lean/Urge/ProvenancePreserve.lean,
-- Coq/UrgeProvenancePreserve.v and Agda/UrgeProvenancePreserve.agda. Provenance is a stamp chain, an admitted DAG
-- commit and a Landauer witness. A move preserves provenance when the post chain extends the prior chain by the prior
-- commit, the DAG endpoints align with the move and the post witness is the move's witness.
--
-- The witness is a typed value, never a bare flag: 'genesisWitness' (no move yet, carrying no claim) or the witness of
-- a move, which only 'movedWitness' builds and only from a move admitted by the one second law
-- ('admissibleHistoryTransition'). A move the second law refuses is a typed 'ProvenanceRefusal' naming its work and
-- the Landauer floor T · H(erased) it falls below. The type is exported abstractly, so no witness exists without its
-- spend; Lean, Coq and Agda carry the second-law proof in the witness itself.
--
-- The theorems are LiquidHaskell proofs (checked when the cabal library liquid-twins builds) over the exact carrier of
-- the Agda twin: an erasure is its erased entropy and the entropy its work dissipates (W / T), both exact rationals,
-- and the second law admits it when the first is at most the second ('admissibleQ'). The refinement of 'MovedQ' is
-- the proof, so 'WitnessQ' has no value that claims an inadmissible move: 'witnessIsSecondLawQ',
-- 'witnessPricesErasureQ', 'preservesChainAppendQ', 'preservesWitnessRetainedQ' and 'postProvenancePreservesQ'. The
-- Double functions above them are the runtime edge, tested in test/Test.hs.
module UMST.UrgeProvenancePreserve
  ( LandauerWitness
  , genesisWitness
  , movedWitness
  , witnessMove
  , ProvenanceRefusal (..)
  , landauerFloor
  , enclosedBitFloor
  , sameMove
  , Provenance (..)
  , genesisProvenance
  , preserves
  , postProvenance
  , QNum
  , ErasureQ (..)
  , admissibleQ
  , WitnessQ (..)
  , movedWitnessQ
  , witnessRecordsQ
  , TransitionQ (..)
  , ProvenanceQ (..)
  , snocQ
  , preservesQ
  , postProvenanceQ
  , witnessIsSecondLawQ
  , witnessPricesErasureQ
  , preservesChainAppendQ
  , preservesWitnessRetainedQ
  , postProvenancePreservesQ
  ) where

import Data.Ratio (Ratio)

#ifdef LIQUID_TWINS
import qualified "umst-formal" UMST.Constants.SI as SI
import qualified "umst-formal" UMST.Process as P
import "umst-formal" UMST.UrgeAdmitKleisli
#else
import qualified UMST.Constants.SI as SI
import qualified UMST.Process as P
import UMST.UrgeAdmitKleisli
#endif

{-@ embed Ratio * as real @-}

-- | The Landauer witness: genesis, or a move admitted by the one second law (constructors not exported).
data LandauerWitness = Genesis | Moved HistoryTransition
  deriving (Show)

-- | A move refused a witness: its work is below the Landauer floor T · H(erased) of the erasure that pays for it.
data ProvenanceRefusal = WorkBelowLandauerFloor { refusedWork :: Double, floorWork :: Double }
  deriving (Eq, Show)

-- | The witness before any move: it records no move and carries no claim.
genesisWitness :: LandauerWitness
genesisWitness = Genesis

-- | The Landauer floor of a move: the bath temperature times the entropy (nats) the move erases.
landauerFloor :: HistoryTransition -> Double
landauerFloor t = P.bathTemp (P.erasureBath (erasureProcess t)) * P.shannon2 (erasedDist t)

-- | The enclosed floor of one erased bit at bath temperature T, an exact rational: T · ln2Lower with
-- ln2Lower = logTwoEnclosureLower < ln 2 (the work lower bound per kelvin is ln2Lower).
enclosedBitFloor :: Rational -> Rational
enclosedBitFloor temp = temp * SI.logTwoEnclosureLower

-- | The witness of a move, built only when the one second law admits the move; otherwise a typed refusal.
movedWitness :: HistoryTransition -> Either ProvenanceRefusal LandauerWitness
movedWitness t
  | admissibleHistoryTransition t = Right (Moved t)
  | otherwise = Left (WorkBelowLandauerFloor (P.work (erasureProcess t)) (landauerFloor t))

-- | The move a witness records: none at genesis.
witnessMove :: LandauerWitness -> Maybe HistoryTransition
witnessMove Genesis = Nothing
witnessMove (Moved t) = Just t

-- | Two moves are the same move: the same snapshots, erasure and erased distribution.
sameMove :: HistoryTransition -> HistoryTransition -> Bool
sameMove a b =
  snap (priorSnapshot a) (priorSnapshot b)
    && snap (postSnapshot a) (postSnapshot b)
    && P.work ea == P.work eb
    && P.bathTemp (P.erasureBath ea) == P.bathTemp (P.erasureBath eb)
    && P.p0 (erasedDist a) == P.p0 (erasedDist b)
  where
    ea = erasureProcess a
    eb = erasureProcess b
    snap x y = commitId x == commitId y && snapHead x == snapHead y

-- | Typed provenance: stamp chain, admitted DAG commit and Landauer witness.
data Provenance = Provenance
  { ucrsChain :: [Int]
  , dagCommit :: Int
  , landauerWitness :: LandauerWitness
  }
  deriving (Show)

-- | Empty provenance at a genesis commit: no stamps, no move witnessed.
genesisProvenance :: Int -> Provenance
genesisProvenance c = Provenance [] c genesisWitness

-- | Preservation: the post extends the stamp chain, aligns the DAG endpoints and carries the move's witness.
preserves :: HistoryTransition -> Provenance -> Provenance -> Bool
preserves t prior post =
  dagCommit prior == commitId (priorSnapshot t)
    && dagCommit post == commitId (postSnapshot t)
    && ucrsChain post == ucrsChain prior ++ [dagCommit prior]
    && maybe False (\m -> sameMove m t && admissibleHistoryTransition t) (witnessMove (landauerWitness post))

-- | The provenance after a move: the stamp chain extended by the prior commit, the DAG at the move's target and the
-- move's witness; a move the second law refuses yields the refusal.
postProvenance :: HistoryTransition -> Provenance -> Either ProvenanceRefusal Provenance
postProvenance t prior =
  Provenance (ucrsChain prior ++ [dagCommit prior]) (commitId (postSnapshot t)) <$> movedWitness t

------------------------------------------------------------------------
-- The exact carrier and the LiquidHaskell proofs
------------------------------------------------------------------------

-- | The exact rationals, the carrier of the entropies.
type QNum = Ratio Integer

-- | An erasure over the exact rationals: the entropy it erases and the entropy its work dissipates (W / T), in nats.
{-@ data ErasureQ = ErasureQ { erasedEntropyQ :: QNum, dissipatedEntropyQ :: QNum } @-}
data ErasureQ = ErasureQ { erasedEntropyQ :: QNum, dissipatedEntropyQ :: QNum }
  deriving (Eq, Show)

-- | The erase case of the second law (Clausius form): the erased entropy is at most the dissipated entropy.
{-@ reflect admissibleQ @-}
admissibleQ :: ErasureQ -> Bool
admissibleQ (ErasureQ h d) = h <= d

-- | The Landauer witness over the exact carrier: genesis, or a move whose erasure the second law admits. The
-- refinement of the field of 'MovedQ' is the second-law proof.
{-@ data WitnessQ = GenesisQ | MovedQ { movedErasureQ :: {e:ErasureQ | admissibleQ e} } @-}
data WitnessQ = GenesisQ | MovedQ ErasureQ
  deriving (Eq, Show)

-- | The witness of a move, when the second law admits it.
movedWitnessQ :: ErasureQ -> Maybe WitnessQ
movedWitnessQ e
  | admissibleQ e = Just (MovedQ e)
  | otherwise = Nothing

-- | The witness records the move with this erasure (twin of witnessMove w = some t); genesis records none.
{-@ reflect witnessRecordsQ @-}
witnessRecordsQ :: WitnessQ -> ErasureQ -> Bool
witnessRecordsQ GenesisQ _ = False
witnessRecordsQ (MovedQ e') e = e' == e

-- | A history move over the exact carrier: its two commit ids and its erasure.
{-@ data TransitionQ = TransitionQ { priorCommitQ :: Int, postCommitQ :: Int, erasureQ :: ErasureQ } @-}
data TransitionQ = TransitionQ { priorCommitQ :: Int, postCommitQ :: Int, erasureQ :: ErasureQ }
  deriving (Eq, Show)

-- | Provenance over the exact carrier: stamp chain, DAG commit and Landauer witness.
{-@ data ProvenanceQ = ProvenanceQ { chainQ :: [Int], dagQ :: Int, witnessQ :: WitnessQ } @-}
data ProvenanceQ = ProvenanceQ { chainQ :: [Int], dagQ :: Int, witnessQ :: WitnessQ }
  deriving (Eq, Show)

-- | A stamp chain extended by one stamp.
{-@ reflect snocQ @-}
snocQ :: [Int] -> Int -> [Int]
snocQ [] x = [x]
snocQ (y : ys) x = y : snocQ ys x

-- | Preservation: the post extends the stamp chain by the prior commit, the DAG endpoints align with the move, and the
-- post witness records the move.
{-@ reflect preservesQ @-}
preservesQ :: TransitionQ -> ProvenanceQ -> ProvenanceQ -> Bool
preservesQ t prior post =
  dagQ prior == priorCommitQ t
    && dagQ post == postCommitQ t
    && chainQ post == snocQ (chainQ prior) (dagQ prior)
    && witnessRecordsQ (witnessQ post) (erasureQ t)

-- | The provenance after an admitted move, built only from a move the second law admits.
{-@ reflect postProvenanceQ @-}
{-@ postProvenanceQ :: t:{TransitionQ | admissibleQ (erasureQ t)} -> ProvenanceQ -> ProvenanceQ @-}
postProvenanceQ :: TransitionQ -> ProvenanceQ -> ProvenanceQ
postProvenanceQ t prior = ProvenanceQ (snocQ (chainQ prior) (dagQ prior)) (postCommitQ t) (MovedQ (erasureQ t))

-- | Twin of witness_is_second_law: a witness that records a move carries that move's erase instance of the second law.
{-@ witnessIsSecondLawQ :: w:WitnessQ -> e:ErasureQ -> {_:() | witnessRecordsQ w e} -> { admissibleQ e } @-}
witnessIsSecondLawQ :: WitnessQ -> ErasureQ -> () -> ()
witnessIsSecondLawQ GenesisQ _ _ = ()
witnessIsSecondLawQ (MovedQ _) _ _ = ()

-- | Twin of witness_prices_erasure (the Agda statement): a witness that records a move bounds it: the erased entropy H
-- is at most the dissipated entropy D = W / T; at a bath T > 0 with work W = D T, T H <= W; and for k_B T >= 0 and
-- any lower enclosure lo <= H of the bit's information (ln2Lower for a uniform bit), k_B T H and k_B T lo are at most
-- k_B T D.
{-@ witnessPricesErasureQ
      :: w:WitnessQ -> e:ErasureQ -> {_:() | witnessRecordsQ w e}
      -> tK:{QNum | tK > 0} -> wK:{QNum | dissipatedEntropyQ e * tK == wK}
      -> kT:{QNum | kT >= 0} -> lo:{QNum | lo <= erasedEntropyQ e}
      -> { erasedEntropyQ e <= dissipatedEntropyQ e
           && tK * erasedEntropyQ e <= wK
           && kT * erasedEntropyQ e <= kT * dissipatedEntropyQ e
           && kT * lo <= kT * dissipatedEntropyQ e } @-}
witnessPricesErasureQ :: WitnessQ -> ErasureQ -> () -> QNum -> QNum -> QNum -> QNum -> ()
witnessPricesErasureQ w e@(ErasureQ _ _) h _ _ _ _ = witnessIsSecondLawQ w e h

-- | Twin of preserves_chain_append.
{-@ preservesChainAppendQ
      :: t:TransitionQ -> prior:ProvenanceQ -> post:{ProvenanceQ | preservesQ t prior post}
      -> { chainQ post == snocQ (chainQ prior) (dagQ prior) } @-}
preservesChainAppendQ :: TransitionQ -> ProvenanceQ -> ProvenanceQ -> ()
preservesChainAppendQ _ _ _ = ()

-- | Twin of preserves_witness_retained: the post witness records the move, which the second law admits.
{-@ preservesWitnessRetainedQ
      :: t:TransitionQ -> prior:ProvenanceQ -> post:{ProvenanceQ | preservesQ t prior post}
      -> { witnessRecordsQ (witnessQ post) (erasureQ t) && admissibleQ (erasureQ t) } @-}
preservesWitnessRetainedQ :: TransitionQ -> ProvenanceQ -> ProvenanceQ -> ()
preservesWitnessRetainedQ t _ post = witnessIsSecondLawQ (witnessQ post) (erasureQ t) ()

-- | Twin of postProvenance_preserves: an admitted move from the prior's commit preserves provenance.
{-@ postProvenancePreservesQ
      :: t:{TransitionQ | admissibleQ (erasureQ t)} -> prior:{ProvenanceQ | dagQ prior == priorCommitQ t}
      -> { preservesQ t prior (postProvenanceQ t prior) } @-}
postProvenancePreservesQ :: TransitionQ -> ProvenanceQ -> ()
postProvenancePreservesQ _ _ = ()
