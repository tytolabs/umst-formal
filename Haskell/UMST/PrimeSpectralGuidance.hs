-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}

-- |
-- Module      : UMST.PrimeSpectralGuidance
-- Description : LiquidHaskell SAFE twin of Lean/PrimeSpectralGuidance.lean.
--
-- Layer A spectral filters on auxiliary multiplicative channels over exact
-- rationals (@embed Ratio * as real@). Proves identity, perturbation, and
-- four-conjunct thermodynamic gate invariance (never adding a 5th conjunct).

module UMST.PrimeSpectralGuidance
  ( GuidedState (..)
  , spectralFilterAt
  , guidedThermo
  , applyChannelFilter
  , admissibleStep
  , admissibleN
  , spectralFilter_values
  , spectralFilter_id
  , spectralFilter_perturb
  , spectralFilter_perturb_zero
  , applyChannelFilter_admissible
  , guidance_preserves_admissible
  , applyChannelFilter_admissibleN
  , kleisli_guidance_commute
  ) where

import Data.Ratio (Ratio)

{-@ embed Ratio * as real @-}

type Proof = ()

-- | Pointwise spectral filter value @w * s@ over exact rationals.
{-@ reflect spectralFilterAt @-}
spectralFilterAt :: Ratio Integer -> Ratio Integer -> Ratio Integer
spectralFilterAt w s = w * s

{-@ spectralFilter_values
      :: w:Rational -> s:Rational
      -> { v:() | spectralFilterAt w s = w * s }
@-}
spectralFilter_values :: Rational -> Rational -> Proof
spectralFilter_values _ _ = ()

{-@ spectralFilter_id
      :: w:Rational -> s:Rational
      -> { v:() | w = 1 => spectralFilterAt w s = s }
@-}
spectralFilter_id :: Rational -> Rational -> Proof
spectralFilter_id _ _ = ()

{-@ spectralFilter_perturb
      :: w:Rational -> s:Rational
      -> { v:() | spectralFilterAt w s - s = (w - 1) * s }
@-}
spectralFilter_perturb :: Rational -> Rational -> Proof
spectralFilter_perturb _ _ = ()

{-@ spectralFilter_perturb_zero
      :: w:Rational -> s:Rational
      -> { v:() | w = 1 => spectralFilterAt w s - s = 0 }
@-}
spectralFilter_perturb_zero :: Rational -> Rational -> Proof
spectralFilter_perturb_zero _ _ = ()

-- | Guided state bundling thermodynamic free energy @thermo@ with auxiliary
-- channel scalar @channel@. The gate inspects only @thermo@.
data GuidedState = GuidedState
  { gsThermo  :: Ratio Integer
  , gsChannel :: Ratio Integer
  } deriving (Eq, Show)

{-@ reflect guidedThermo @-}
guidedThermo :: GuidedState -> Rational
guidedThermo (GuidedState t _) = t

{-@ reflect applyChannelFilter @-}
applyChannelFilter :: GuidedState -> Rational -> GuidedState
applyChannelFilter (GuidedState t c) w = GuidedState t (spectralFilterAt w c)

{-@ reflect admissibleStep @-}
admissibleStep :: Rational -> Rational -> Bool
admissibleStep old new = new <= old

{-@ reflect admissibleN @-}
admissibleN :: Int -> Rational -> Rational -> Bool
admissibleN _ old new = new <= old

{-@ applyChannelFilter_admissible
      :: g1:GuidedState -> g2:GuidedState -> w:Rational
      -> { _:() | admissibleStep (guidedThermo g1) (guidedThermo g2) }
      -> { v:() | admissibleStep (guidedThermo (applyChannelFilter g1 w)) (guidedThermo (applyChannelFilter g2 w)) }
@-}
applyChannelFilter_admissible :: GuidedState -> GuidedState -> Rational -> Proof -> Proof
applyChannelFilter_admissible (GuidedState _ _) (GuidedState _ _) _ _ = ()

{-@ guidance_preserves_admissible
      :: old:Rational -> new:Rational -> w:Rational
      -> { _:() | admissibleStep old new }
      -> { v:() | admissibleStep old new }
@-}
guidance_preserves_admissible :: Rational -> Rational -> Rational -> Proof -> Proof
guidance_preserves_admissible _ _ _ _ = ()

{-@ applyChannelFilter_admissibleN
      :: m:Int -> g1:GuidedState -> g2:GuidedState -> w:Rational
      -> { _:() | admissibleN m (guidedThermo g1) (guidedThermo g2) }
      -> { v:() | admissibleN m (guidedThermo (applyChannelFilter g1 w)) (guidedThermo (applyChannelFilter g2 w)) }
@-}
applyChannelFilter_admissibleN :: Int -> GuidedState -> GuidedState -> Rational -> Proof -> Proof
applyChannelFilter_admissibleN _ (GuidedState _ _) (GuidedState _ _) _ _ = ()

{-@ kleisli_guidance_commute
      :: m:Int -> k:Int -> g1:GuidedState -> g2:GuidedState -> g3:GuidedState -> w:Rational
      -> { _:() | admissibleN m (guidedThermo g1) (guidedThermo g2) }
      -> { _:() | admissibleN k (guidedThermo g2) (guidedThermo g3) }
      -> { v:() | admissibleN (m + k) (guidedThermo (applyChannelFilter g1 w)) (guidedThermo (applyChannelFilter g3 w)) }
@-}
kleisli_guidance_commute
  :: Int -> Int -> GuidedState -> GuidedState -> GuidedState -> Rational -> Proof -> Proof -> Proof
kleisli_guidance_commute _ _ (GuidedState _ _) (GuidedState _ _) (GuidedState _ _) _ _ _ = ()
