{-@ LIQUID "--reflection" @-}
-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- | Haskell twin of Lean/Crypto/SideChannel.lean (FORMAL-CRYPTO-NO-VACUOUS-STATEMENT; DRAFT on wip/pq-fable), as a
-- LiquidHaskell proof.
-- crypto.side_channel.from_hypothesis: the amplitude bound is a refinement of the model's field, and upperBound
-- returns it with the bound in its type. Amplitudes are exact rationals, as in the Agda twin (the Lean twin is over
-- ℝ; the bound is the same inequality at a rational value); Liquid reads Rational as the SMT reals.
module UMST.Crypto.SideChannel
  ( Spec (..)
  , upperBound
  ) where

import Data.Ratio (Ratio)
import UMST.Crypto.CryptoHypothesis (Record)

{-@ embed Ratio * as real @-}

{-@ data Spec c o = Spec { amplitudeBound :: c -> o -> {v:Rational | v <= 1}, bridge :: Record } @-}
data Spec c o = Spec
  { amplitudeBound :: c -> o -> Ratio Integer
  , bridge :: Record
  }

-- | crypto.side_channel.from_hypothesis
{-@ upperBound :: Spec c o -> c -> o -> {v:Rational | v <= 1} @-}
upperBound :: Spec c o -> c -> o -> Rational
upperBound s c o = amplitudeBound s c o
