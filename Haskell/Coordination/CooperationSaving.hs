-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- Twin of Lean/Coordination/CooperationSaving.lean, Coq/Coordination/CooperationSaving.v and
-- Agda/Coordination/CooperationSaving.agda over exact rationals, as LiquidHaskell proofs
-- (checked SAFE when the cabal library liquid-twins builds).
--
-- Proves cooperation saving directly from the erase case of SecondLaw:
--   * joint_erasure_sub_additive: H(A,B) <= H(A) + H(B) from I(A;B) >= 0;
--   * mutualInformation_le_entropyY: I(A;B) <= H(B) from H(A) <= H(A,B);
--   * glued_floor_saving: gluedFloor = separateFloor - savingFloor and 0 <= savingFloor <= kBT * min(H(A), H(B));
--   * coordinationSaving_secondLaw: W_A + W_B - W_AB <= excess_A + excess_B + kBT * I(A;B);
--   * cooperation_amortised: netSaving = e * (n * I - b), positive iff b < n * I, non-positive at n = 1 for I <= b.
module Coordination.CooperationSaving
  ( mi
  , minQ
  , separateFloor
  , gluedFloor
  , savingFloor
  , netCooperationSaving
  , joint_erasure_sub_additive
  , mutualInformation_le_entropyY
  , savingFloor_pos_iff
  , glued_floor_saving
  , joint_erasure_secondLaw
  , coordinationSaving_secondLaw
  , cooperation_amortised
  ) where

import Data.Ratio (Ratio)

{-@ embed Ratio * as real @-}

{-@ reflect mi @-}
mi :: Rational -> Rational -> Rational -> Rational
mi hA hB hAB = hA + hB - hAB

{-@ reflect minQ @-}
minQ :: Rational -> Rational -> Rational
minQ a b = if a <= b then a else b

{-@ reflect separateFloor @-}
separateFloor :: Rational -> Rational -> Rational -> Rational
separateFloor kBT hA hB = kBT * (hA + hB)

{-@ reflect gluedFloor @-}
gluedFloor :: Rational -> Rational -> Rational
gluedFloor kBT hAB = kBT * hAB

{-@ reflect savingFloor @-}
savingFloor :: Rational -> Rational -> Rational -> Rational -> Rational
savingFloor kBT hA hB hAB = kBT * mi hA hB hAB

{-@ reflect netCooperationSaving @-}
netCooperationSaving :: Rational -> Rational -> Rational -> Rational -> Rational
netCooperationSaving e uses sharedBits exchangedBits =
  uses * (sharedBits * e) - exchangedBits * e

{-@ joint_erasure_sub_additive :: hA:Rational -> hB:Rational -> hAB:Rational
      -> { 0 <= mi hA hB hAB => hAB <= hA + hB } @-}
joint_erasure_sub_additive :: Ratio Integer -> Ratio Integer -> Ratio Integer -> ()
joint_erasure_sub_additive _ _ _ = ()

{-@ mutualInformation_le_entropyY :: hA:Rational -> hB:Rational -> hAB:Rational
      -> { hA <= hAB => mi hA hB hAB <= hB } @-}
mutualInformation_le_entropyY :: Ratio Integer -> Ratio Integer -> Ratio Integer -> ()
mutualInformation_le_entropyY _ _ _ = ()

{-@ savingFloor_pos_iff :: kBT:Rational -> hA:Rational -> hB:Rational -> hAB:Rational
      -> { 0 < kBT => ((0 < savingFloor kBT hA hB hAB) <=> (0 < mi hA hB hAB)) } @-}
savingFloor_pos_iff :: Ratio Integer -> Ratio Integer -> Ratio Integer -> Ratio Integer -> ()
savingFloor_pos_iff _ _ _ _ = ()

{-@ glued_floor_saving :: kBT:Rational -> hA:Rational -> hB:Rational -> hAB:Rational
      -> { 0 < kBT && 0 <= mi hA hB hAB && mi hA hB hAB <= hA && mi hA hB hAB <= hB
           => gluedFloor kBT hAB == separateFloor kBT hA hB - savingFloor kBT hA hB hAB
              && 0 <= savingFloor kBT hA hB hAB
              && savingFloor kBT hA hB hAB <= kBT * minQ hA hB } @-}
glued_floor_saving :: Ratio Integer -> Ratio Integer -> Ratio Integer -> Ratio Integer -> ()
glued_floor_saving _ hA hB _ = if hA <= hB then () else ()

{-@ joint_erasure_secondLaw :: kBT:Rational -> wAB:Rational -> hAB:Rational
      -> { kBT * hAB <= wAB => gluedFloor kBT hAB <= wAB } @-}
joint_erasure_secondLaw :: Ratio Integer -> Ratio Integer -> Ratio Integer -> ()
joint_erasure_secondLaw _ _ _ = ()

{-@ coordinationSaving_secondLaw :: kBT:Rational -> wA:Rational -> wB:Rational -> wAB:Rational
      -> hA:Rational -> hB:Rational -> hAB:Rational
      -> { kBT * hA <= wA && kBT * hB <= wB && kBT * hAB <= wAB
           => 0 <= wA - kBT * hA
              && 0 <= wB - kBT * hB
              && wA + wB - wAB <= (wA - kBT * hA) + (wB - kBT * hB) + savingFloor kBT hA hB hAB } @-}
coordinationSaving_secondLaw
  :: Ratio Integer -> Ratio Integer -> Ratio Integer -> Ratio Integer
  -> Ratio Integer -> Ratio Integer -> Ratio Integer -> ()
coordinationSaving_secondLaw _ _ _ _ _ _ _ = ()

{-@ cooperation_amortised :: e:Rational -> uses:Rational -> sharedBits:Rational -> exchangedBits:Rational
      -> { 0 < e
           => netCooperationSaving e uses sharedBits exchangedBits == e * (uses * sharedBits - exchangedBits)
              && ((0 < netCooperationSaving e uses sharedBits exchangedBits) <=> (exchangedBits < uses * sharedBits))
              && ((uses == 1 && sharedBits <= exchangedBits) => netCooperationSaving e uses sharedBits exchangedBits <= 0) } @-}
cooperation_amortised :: Ratio Integer -> Ratio Integer -> Ratio Integer -> Ratio Integer -> ()
cooperation_amortised _ _ _ _ = ()
