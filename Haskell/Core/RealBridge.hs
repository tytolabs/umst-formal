-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- Twin of Lean/Core/RealBridge.lean, Coq/Core/RealBridge.v and Agda/Core/RealBridge.agda
-- over exact rationals, as LiquidHaskell proofs (checked SAFE in liquid-twins).
module Core.RealBridge
  ( coreAdmissible_iff_secondLaw_generic
  , cand_secondLaw_generic
  , jointFreeEnergy_toReal
  , erase_cert_sound
  , erase_cert_refutes
  , feedback_cert_sound
  ) where

import Data.Ratio (Ratio)

{-@ embed Ratio * as real @-}

{-@ predicate MassBall DO DN DELTA = (0 <= DN - DO => DN - DO <= DELTA) && (DN - DO < 0 => DO - DN <= DELTA) @-}
{-@ predicate CoreAdm DO FO DN FN DELTA = MassBall DO DN DELTA && FN <= FO @-}

{-@ coreAdmissible_iff_secondLaw_generic :: dOld:Rational -> fOld:Rational
      -> dNew:Rational -> fNew:Rational -> delta:Rational
      -> { CoreAdm dOld fOld dNew fNew delta
           <=> (dOld - delta <= dNew && dNew <= dOld + delta && fNew <= fOld) } @-}
coreAdmissible_iff_secondLaw_generic
  :: Ratio Integer -> Ratio Integer -> Ratio Integer -> Ratio Integer -> Ratio Integer -> ()
coreAdmissible_iff_secondLaw_generic _ _ _ _ _ = ()

{-@ cand_secondLaw_generic :: dOld:Rational -> fOld:Rational
      -> dNew:Rational -> fNew:Rational -> delta:Rational
      -> { CoreAdm dOld fOld dNew fNew delta
           => (dOld - delta <= dNew && dNew <= dOld + delta && fNew <= fOld) } @-}
cand_secondLaw_generic
  :: Ratio Integer -> Ratio Integer -> Ratio Integer -> Ratio Integer -> Ratio Integer -> ()
cand_secondLaw_generic _ _ _ _ _ = ()

{-@ jointFreeEnergy_toReal :: u:Rational -> t:Rational -> s:Rational -> i:Rational
      -> { u - t * s - t * i == u - (t * s + t * i) } @-}
jointFreeEnergy_toReal
  :: Ratio Integer -> Ratio Integer -> Ratio Integer -> Ratio Integer -> ()
jointFreeEnergy_toReal _ _ _ _ = ()

{-@ erase_cert_sound :: t:Rational -> w:Rational -> bits:Rational
      -> ln2Val:Rational -> ln2Hi:Rational
      -> { 0 < t && 0 <= bits && ln2Val <= ln2Hi && bits * t * ln2Hi <= w
           => bits * t * ln2Val <= w } @-}
erase_cert_sound
  :: Ratio Integer -> Ratio Integer -> Ratio Integer -> Ratio Integer -> Ratio Integer -> ()
erase_cert_sound _ _ _ _ _ = ()

{-@ erase_cert_refutes :: t:Rational -> w:Rational -> bits:Rational
      -> ln2Val:Rational -> ln2Lo:Rational
      -> { 0 < t && 0 < bits && ln2Lo <= ln2Val && w < bits * t * ln2Lo
           => not (bits * t * ln2Val <= w) } @-}
erase_cert_refutes
  :: Ratio Integer -> Ratio Integer -> Ratio Integer -> Ratio Integer -> Ratio Integer -> ()
erase_cert_refutes _ _ _ _ _ = ()

{-@ feedback_cert_sound :: kBT:Rational -> extWork:Rational -> dF:Rational
      -> iLo:Rational -> iTrue:Rational
      -> { 0 < kBT && iLo <= iTrue && extWork <= (0 - dF) + kBT * iLo
           => extWork <= (0 - dF) + kBT * iTrue } @-}
feedback_cert_sound
  :: Ratio Integer -> Ratio Integer -> Ratio Integer -> Ratio Integer -> Ratio Integer -> ()
feedback_cert_sound _ _ _ _ _ = ()
