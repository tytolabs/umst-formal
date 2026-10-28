-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- Twin of Lean/Urge/ExactRatFreeEnergy.lean, Coq/UrgeExactRatFreeEnergy.v and Agda/UrgeExactRatFreeEnergy.agda: the
-- executable joint free energy F and the candidate energy of selection are exact rationals, the global free energy
-- of a candidate is its candidate energy, and the strict-improvement comparison and the argmin of selection read the
-- same exact values. Each theorem is a LiquidHaskell proof over UMST.Excitement (checked when the cabal library
-- liquid-twins builds); the joint free energy is a parameter, as in the Coq section and the Agda module.
module UMST.UrgeExactRatFreeEnergy
  ( ExecutableFCarrier
  , executableF
  , globalFreeEnergyCand
  , executableCandEnergy
  , exactRatFreeEnergyIdentity
  , executableCandEnergy_eq_candEnergy
  , executableCandEnergy_eq_globalFreeEnergyCand
  , exactRatFreeEnergyIdentityHolds
  , select_strictImprovement_exact_rat
  , pickMin_uses_exact_rat_energy
  ) where

import Data.Ratio (Ratio)
import UMST.Excitement (Cand (..), candEnergy)

{-@ embed Ratio * as real @-}

-- | The carrier of the executable free energy: the exact rationals.
type ExecutableFCarrier = Ratio Integer

-- | The executable joint free energy F of a state.
{-@ reflect executableF @-}
executableF :: (s -> Rational) -> s -> ExecutableFCarrier
executableF jointFreeEnergy s = jointFreeEnergy s

-- | The global free energy of a candidate: its target's joint free energy and its ledger total.
{-@ reflect globalFreeEnergyCand @-}
globalFreeEnergyCand :: (s -> Rational) -> Cand s -> Rational
globalFreeEnergyCand jointFreeEnergy c = jointFreeEnergy (tgt c) + ledger c

-- | The candidate energy as the executable carrier holds it.
{-@ reflect executableCandEnergy @-}
executableCandEnergy :: (s -> Rational) -> Cand s -> ExecutableFCarrier
executableCandEnergy jointFreeEnergy c = candEnergy jointFreeEnergy c

-- | Lean's exactRatFreeEnergyIdentity at a state and a witness: the executable F is the exact rational @q@ and so is
-- the joint free energy it reads (the proposition quantifies the state and asks for such a @q@).
{-@ reflect exactRatFreeEnergyIdentity @-}
exactRatFreeEnergyIdentity :: (s -> Rational) -> s -> Rational -> Bool
exactRatFreeEnergyIdentity jointFreeEnergy s q = executableF jointFreeEnergy s == q && jointFreeEnergy s == q

{-@ executableCandEnergy_eq_candEnergy
      :: f:(s -> Rational) -> c:Cand s -> { executableCandEnergy f c == candEnergy f c } @-}
executableCandEnergy_eq_candEnergy :: (s -> Rational) -> Cand s -> ()
executableCandEnergy_eq_candEnergy _ _ = ()

{-@ executableCandEnergy_eq_globalFreeEnergyCand
      :: f:(s -> Rational) -> c:Cand s -> { executableCandEnergy f c == globalFreeEnergyCand f c } @-}
executableCandEnergy_eq_globalFreeEnergyCand :: (s -> Rational) -> Cand s -> ()
executableCandEnergy_eq_globalFreeEnergyCand _ _ = ()

-- | The existence proof: the witness is the joint free energy itself, returned with the identity as its refinement.
{-@ exactRatFreeEnergyIdentityHolds
      :: f:(s -> Rational) -> s:s -> {q:Rational | exactRatFreeEnergyIdentity f s q} @-}
exactRatFreeEnergyIdentityHolds :: (s -> Rational) -> s -> Rational
exactRatFreeEnergyIdentityHolds f s = f s

{-@ select_strictImprovement_exact_rat
      :: f:(s -> Rational) -> src:s -> c:Cand s
      -> { (candEnergy f c < f src) <=> (executableCandEnergy f c < executableF f src) } @-}
select_strictImprovement_exact_rat :: (s -> Rational) -> s -> Cand s -> ()
select_strictImprovement_exact_rat _ _ _ = ()

{-@ pickMin_uses_exact_rat_energy
      :: f:(s -> Rational) -> acc:Maybe (Cand s) -> c:Cand s -> { candEnergy f c == executableCandEnergy f c } @-}
pickMin_uses_exact_rat_energy :: (s -> Rational) -> Maybe (Cand s) -> Cand s -> ()
pickMin_uses_exact_rat_energy _ _ _ = ()
