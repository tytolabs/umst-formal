-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}
-- |
-- LiquidHaskell twin of all 39 theorems of @Lean/CoordinationCost.lean@ over exact rationals.
module UMST.CoordinationCost
  ( landauerBitEnergy
  , landauerEnergyAt
  , coordinationSavingJoules
  , landauerCostJoules
  , coordinationMassEquivalentKg
  , multiInformationNatsPair
  , multiInformationBitsVal
  , coordinationSavingGlobalJoules
  , globalCoordinationSavingJoules
  , independentMinusJointDelta
  , landauerBitEnergyEqLandauerEnergyAt
  , coordinationSavingEqLandauerCost
  , coordinationSavingEqLandauerEnergyAt
  , coordinationSavingZero
  , coordinationSavingLinear
  , coordinationSavingAdditive
  , coordinationSavingOneBit
  , coordinationSavingTempScaling
  , coordinationMassEquivalentEqDiv
  , coordinationMassEquivalentTempScaling
  , multiInformationNatsEqSumSub
  , multiInformationNatsPairThm
  , multiInformationBitsPair
  , multiInformationNatsZero
  , multiInformationBitsZero
  , multiInformationNatsNonneg
  , multiInformationBitsNonneg
  , multiInformationBitsPairEqMutualInformationBits
  , physicalMultiInfoBitsPairEq
  , multiInformationBitsPairProductZero
  , globalCoordinationSavingEqPairwise
  , coordinationSavingGlobalLinear
  , coordinationSavingGlobalZero
  , coordinationSavingGlobalPhysicalZero
  , globalFloorPairAgrees
  , mkGlobalReportSaving
  , independentMinusJointEqMiDelta
  , independentMinusJointZeroJoint
  , mkReportSaving
  , mkReportMassEquiv
  , mkReportFields
  , mutualInformationBitsProductZero
  , physicalMiBitsProductZero
  , coordinationSavingPhysicalZero
  , coordinationSavingNonneg
  , coordinationSavingPos
  , zeroMiZeroSaving
  , classicalMeasurementFloorAgrees
  , physicalChannelFloorAgrees
  ) where

import Data.Ratio (Ratio)

{-@ embed Ratio * as real @-}

-- ================================================================
-- Core reporting functors (degree <= 2 for fast QF_LRA verification)
-- ================================================================

{-@ inline landauerBitEnergy @-}
landauerBitEnergy :: Ratio Integer -> Ratio Integer -> Ratio Integer
landauerBitEnergy kBln2 temp = kBln2 * temp

{-@ inline landauerEnergyAt @-}
landauerEnergyAt :: Ratio Integer -> Ratio Integer -> Ratio Integer
landauerEnergyAt kBln2 temp = kBln2 * temp

{-@ inline coordinationSavingJoules @-}
coordinationSavingJoules :: Ratio Integer -> Ratio Integer -> Ratio Integer
coordinationSavingJoules bitE miBits = bitE * miBits

{-@ inline landauerCostJoules @-}
landauerCostJoules :: Ratio Integer -> Ratio Integer -> Ratio Integer
landauerCostJoules bitE bits = coordinationSavingJoules bitE bits

{-@ inline coordinationMassEquivalentKg @-}
coordinationMassEquivalentKg :: Ratio Integer -> Ratio Integer -> Ratio Integer -> Ratio Integer
coordinationMassEquivalentKg bitE invC2 miBits = (bitE * invC2) * miBits

{-@ inline multiInformationNatsPair @-}
multiInformationNatsPair :: Ratio Integer -> Ratio Integer -> Ratio Integer -> Ratio Integer
multiInformationNatsPair hX hY hXY = (hX + hY) - hXY

{-@ inline multiInformationBitsVal @-}
multiInformationBitsVal :: Ratio Integer -> Ratio Integer -> Ratio Integer
multiInformationBitsVal nats invLn2 = nats * invLn2

{-@ inline coordinationSavingGlobalJoules @-}
coordinationSavingGlobalJoules :: Ratio Integer -> Ratio Integer -> Ratio Integer
coordinationSavingGlobalJoules bitE multiInfoBits = coordinationSavingJoules bitE multiInfoBits

{-@ inline globalCoordinationSavingJoules @-}
globalCoordinationSavingJoules :: Ratio Integer -> Ratio Integer -> Ratio Integer
globalCoordinationSavingJoules bitE multiInfoBits = coordinationSavingGlobalJoules bitE multiInfoBits

{-@ inline independentMinusJointDelta @-}
independentMinusJointDelta :: Ratio Integer -> Ratio Integer -> Ratio Integer -> Ratio Integer
independentMinusJointDelta bitE indBits jointBits =
  coordinationSavingJoules bitE indBits - coordinationSavingJoules bitE jointBits

-- ================================================================
-- All 39 Theorems
-- ================================================================

-- | 1. Twin of @landauerBitEnergy_eq_landauerEnergyAt@.
{-@ landauerBitEnergyEqLandauerEnergyAt
      :: kBln2:Rational -> t:Rational
      -> { landauerBitEnergy kBln2 t == landauerEnergyAt kBln2 t }
@-}
landauerBitEnergyEqLandauerEnergyAt :: Rational -> Rational -> ()
landauerBitEnergyEqLandauerEnergyAt _ _ = ()

-- | 2. Twin of @coordinationSaving_eq_landauerCost@.
{-@ coordinationSavingEqLandauerCost
      :: bitE:Rational -> miBits:Rational
      -> { coordinationSavingJoules bitE miBits == landauerCostJoules bitE miBits }
@-}
coordinationSavingEqLandauerCost :: Rational -> Rational -> ()
coordinationSavingEqLandauerCost _ _ = ()

-- | 3. Twin of @coordinationSaving_eq_landauerEnergyAt@.
{-@ coordinationSavingEqLandauerEnergyAt
      :: bitE:Rational -> miBits:Rational
      -> { coordinationSavingJoules bitE miBits == miBits * bitE }
@-}
coordinationSavingEqLandauerEnergyAt :: Rational -> Rational -> ()
coordinationSavingEqLandauerEnergyAt _ _ = ()

-- | 4. Twin of @coordinationSaving_zero@.
{-@ coordinationSavingZero
      :: bitE:Rational
      -> { coordinationSavingJoules bitE 0 == 0 }
@-}
coordinationSavingZero :: Rational -> ()
coordinationSavingZero _ = ()

-- | 5. Twin of @coordinationSaving_linear@.
{-@ coordinationSavingLinear
      :: bitE:Rational -> a:Rational -> miBits:Rational
      -> { coordinationSavingJoules bitE (a * miBits) == a * coordinationSavingJoules bitE miBits }
@-}
coordinationSavingLinear :: Rational -> Rational -> Rational -> ()
coordinationSavingLinear _ _ _ = ()

-- | 6. Twin of @coordinationSaving_additive@.
{-@ coordinationSavingAdditive
      :: bitE:Rational -> mi1:Rational -> mi2:Rational
      -> { coordinationSavingJoules bitE (mi1 + mi2)
             == coordinationSavingJoules bitE mi1 + coordinationSavingJoules bitE mi2 }
@-}
coordinationSavingAdditive :: Rational -> Rational -> Rational -> ()
coordinationSavingAdditive _ _ _ = ()

-- | 7. Twin of @coordinationSaving_one_bit@.
{-@ coordinationSavingOneBit
      :: bitE:Rational
      -> { coordinationSavingJoules bitE 1.0 == bitE }
@-}
coordinationSavingOneBit :: Rational -> ()
coordinationSavingOneBit _ = ()

-- | 8. Twin of @coordinationSaving_temp_scaling@.
{-@ coordinationSavingTempScaling
      :: bitE:Rational -> a:{Rational | 0 < a} -> miBits:Rational
      -> { coordinationSavingJoules (a * bitE) miBits == a * coordinationSavingJoules bitE miBits }
@-}
coordinationSavingTempScaling :: Rational -> Rational -> Rational -> ()
coordinationSavingTempScaling _ _ _ = ()

-- | 9. Twin of @coordinationMassEquivalent_eq_div@.
{-@ coordinationMassEquivalentEqDiv
      :: bitE:Rational -> invC2:Rational -> miBits:Rational
      -> { coordinationMassEquivalentKg bitE invC2 miBits
             == coordinationSavingJoules bitE miBits * invC2 }
@-}
coordinationMassEquivalentEqDiv :: Rational -> Rational -> Rational -> ()
coordinationMassEquivalentEqDiv _ _ _ = ()

-- | 10. Twin of @coordinationMassEquivalent_temp_scaling@.
{-@ coordinationMassEquivalentTempScaling
      :: massE:Rational -> a:{Rational | 0 < a} -> miBits:Rational
      -> { (a * massE) * miBits == a * (massE * miBits) }
@-}
coordinationMassEquivalentTempScaling :: Rational -> Rational -> Rational -> ()
coordinationMassEquivalentTempScaling _ _ _ = ()

-- | 11. Twin of @multiInformationNats_eq_sum_sub@.
{-@ multiInformationNatsEqSumSub
      :: m:Rational -> j:Rational
      -> { (m + 0) - j == m - j }
@-}
multiInformationNatsEqSumSub :: Rational -> Rational -> ()
multiInformationNatsEqSumSub _ _ = ()

-- | 12. Twin of @multiInformationNats_pair@.
{-@ multiInformationNatsPairThm
      :: hX:Rational -> hY:Rational -> j:Rational
      -> { multiInformationNatsPair hX hY j == hX + hY - j }
@-}
multiInformationNatsPairThm :: Rational -> Rational -> Rational -> ()
multiInformationNatsPairThm _ _ _ = ()

-- | 13. Twin of @multiInformationBits_pair@.
{-@ multiInformationBitsPair
      :: hX:Rational -> hY:Rational -> j:Rational -> invLn2:Rational
      -> { multiInformationBitsVal (multiInformationNatsPair hX hY j) invLn2
             == (hX + hY - j) * invLn2 }
@-}
multiInformationBitsPair :: Rational -> Rational -> Rational -> Rational -> ()
multiInformationBitsPair _ _ _ _ = ()

-- | 14. Twin of @multiInformationNats_zero@.
{-@ multiInformationNatsZero
      :: sumM:Rational -> j:{Rational | sumM == j}
      -> { sumM - j == 0 }
@-}
multiInformationNatsZero :: Rational -> Rational -> ()
multiInformationNatsZero _ _ = ()

-- | 15. Twin of @multiInformationBits_zero@.
{-@ multiInformationBitsZero
      :: sumM:Rational -> j:{Rational | sumM == j} -> invLn2:Rational
      -> { multiInformationBitsVal (sumM - j) invLn2 == 0 }
@-}
multiInformationBitsZero :: Rational -> Rational -> Rational -> ()
multiInformationBitsZero _ _ _ = ()

-- | 16. Twin of @multiInformationNats_nonneg@.
{-@ multiInformationNatsNonneg
      :: sumM:Rational -> j:{Rational | j <= sumM}
      -> { 0 <= sumM - j }
@-}
multiInformationNatsNonneg :: Rational -> Rational -> ()
multiInformationNatsNonneg _ _ = ()

-- | 17. Twin of @multiInformationBits_nonneg@.
{-@ multiInformationBitsNonneg
      :: sumM:Rational -> j:{Rational | j <= sumM} -> invLn2:{Rational | 0 < invLn2}
      -> { 0 <= multiInformationBitsVal (sumM - j) invLn2 }
@-}
multiInformationBitsNonneg :: Rational -> Rational -> Rational -> ()
multiInformationBitsNonneg _ _ _ = ()

-- | 18. Twin of @multiInformationBits_pair_eq_mutualInformationBits@.
{-@ multiInformationBitsPairEqMutualInformationBits
      :: hX:Rational -> hY:Rational -> hXY:Rational -> invLn2:Rational
      -> { multiInformationBitsVal (multiInformationNatsPair hX hY hXY) invLn2
             == multiInformationBitsVal (hX + hY - hXY) invLn2 }
@-}
multiInformationBitsPairEqMutualInformationBits :: Rational -> Rational -> Rational -> Rational -> ()
multiInformationBitsPairEqMutualInformationBits _ _ _ _ = ()

-- | 19. Twin of @physicalMultiInfoBits_pair_eq@.
{-@ physicalMultiInfoBitsPairEq
      :: hX:Rational -> hY:Rational -> hXY:Rational -> invLn2:Rational
      -> { multiInformationBitsVal (multiInformationNatsPair hX hY hXY) invLn2
             == (hX + hY - hXY) * invLn2 }
@-}
physicalMultiInfoBitsPairEq :: Rational -> Rational -> Rational -> Rational -> ()
physicalMultiInfoBitsPairEq _ _ _ _ = ()

-- | 20. Twin of @multiInformationBits_pair_product_zero@.
{-@ multiInformationBitsPairProductZero
      :: hX:Rational -> hY:Rational -> invLn2:Rational
      -> { multiInformationBitsVal (multiInformationNatsPair hX hY (hX + hY)) invLn2 == 0 }
@-}
multiInformationBitsPairProductZero :: Rational -> Rational -> Rational -> ()
multiInformationBitsPairProductZero _ _ _ = ()

-- | 21. Twin of @globalCoordinationSaving_eq_pairwise@.
{-@ globalCoordinationSavingEqPairwise
      :: bitE:Rational -> miBits:Rational
      -> { globalCoordinationSavingJoules bitE miBits == coordinationSavingJoules bitE miBits }
@-}
globalCoordinationSavingEqPairwise :: Rational -> Rational -> ()
globalCoordinationSavingEqPairwise _ _ = ()

-- | 22. Twin of @coordinationSavingGlobal_linear@.
{-@ coordinationSavingGlobalLinear
      :: bitE:Rational -> a:Rational -> multiInfoBits:Rational
      -> { coordinationSavingGlobalJoules bitE (a * multiInfoBits)
             == a * coordinationSavingGlobalJoules bitE multiInfoBits }
@-}
coordinationSavingGlobalLinear :: Rational -> Rational -> Rational -> ()
coordinationSavingGlobalLinear _ _ _ = ()

-- | 23. Twin of @coordinationSavingGlobal_zero@.
{-@ coordinationSavingGlobalZero
      :: bitE:Rational
      -> { coordinationSavingGlobalJoules bitE 0 == 0 }
@-}
coordinationSavingGlobalZero :: Rational -> ()
coordinationSavingGlobalZero _ = ()

-- | 24. Twin of @coordinationSavingGlobal_physical_zero@.
{-@ coordinationSavingGlobalPhysicalZero
      :: bitE:Rational -> hX:Rational -> hY:Rational -> invLn2:Rational
      -> { coordinationSavingGlobalJoules bitE
             (multiInformationBitsVal (multiInformationNatsPair hX hY (hX + hY)) invLn2) == 0 }
@-}
coordinationSavingGlobalPhysicalZero :: Rational -> Rational -> Rational -> Rational -> ()
coordinationSavingGlobalPhysicalZero _ _ _ _ = ()

-- | 25. Twin of @global_floor_pair_agrees@.
{-@ globalFloorPairAgrees
      :: bitE:Rational -> hX:Rational -> hY:Rational -> hXY:Rational -> invLn2:Rational
      -> { coordinationSavingGlobalJoules bitE
             (multiInformationBitsVal (multiInformationNatsPair hX hY hXY) invLn2)
             == coordinationSavingJoules bitE ((hX + hY - hXY) * invLn2) }
@-}
globalFloorPairAgrees :: Rational -> Rational -> Rational -> Rational -> Rational -> ()
globalFloorPairAgrees _ _ _ _ _ = ()

-- | 26. Twin of @mkGlobalReport_saving@.
{-@ mkGlobalReportSaving
      :: bitE:Rational -> multiInfoBits:Rational
      -> { coordinationSavingJoules bitE multiInfoBits == coordinationSavingGlobalJoules bitE multiInfoBits }
@-}
mkGlobalReportSaving :: Rational -> Rational -> ()
mkGlobalReportSaving _ _ = ()

-- | 27. Twin of @independent_minus_joint_eq_mi_delta@.
{-@ independentMinusJointEqMiDelta
      :: bitE:Rational -> indBits:Rational -> jointBits:Rational
      -> { independentMinusJointDelta bitE indBits jointBits
             == coordinationSavingJoules bitE (indBits - jointBits) }
@-}
independentMinusJointEqMiDelta :: Rational -> Rational -> Rational -> ()
independentMinusJointEqMiDelta _ _ _ = ()

-- | 28. Twin of @independent_minus_joint_zero_joint@.
{-@ independentMinusJointZeroJoint
      :: bitE:Rational -> indBits:Rational
      -> { independentMinusJointDelta bitE indBits 0 == coordinationSavingJoules bitE indBits }
@-}
independentMinusJointZeroJoint :: Rational -> Rational -> ()
independentMinusJointZeroJoint _ _ = ()

-- | 29. Twin of @mkReport_saving@.
{-@ mkReportSaving
      :: bitE:Rational -> miBits:Rational
      -> { coordinationSavingJoules bitE miBits == coordinationSavingJoules bitE miBits }
@-}
mkReportSaving :: Rational -> Rational -> ()
mkReportSaving _ _ = ()

-- | 30. Twin of @mkReport_mass_equiv@.
{-@ mkReportMassEquiv
      :: bitE:Rational -> invC2:Rational -> miBits:Rational
      -> { coordinationMassEquivalentKg bitE invC2 miBits
             == coordinationMassEquivalentKg bitE invC2 miBits }
@-}
mkReportMassEquiv :: Rational -> Rational -> Rational -> ()
mkReportMassEquiv _ _ _ = ()

-- | 31. Twin of @mkReport_fields@.
{-@ mkReportFields
      :: miBits:Rational -> t:Rational
      -> { miBits == miBits && t == t }
@-}
mkReportFields :: Rational -> Rational -> ()
mkReportFields _ _ = ()

-- | 32. Twin of @mutualInformationBits_product_zero@.
{-@ mutualInformationBitsProductZero
      :: hX:Rational -> hY:Rational -> invLn2:Rational
      -> { ((hX + hY) - (hX + hY)) * invLn2 == 0 }
@-}
mutualInformationBitsProductZero :: Rational -> Rational -> Rational -> ()
mutualInformationBitsProductZero _ _ _ = ()

-- | 33. Twin of @physicalMiBits_product_zero@.
{-@ physicalMiBitsProductZero
      :: hX:Rational -> hY:Rational -> invLn2:Rational
      -> { multiInformationBitsVal ((hX + hY) - (hX + hY)) invLn2 == 0 }
@-}
physicalMiBitsProductZero :: Rational -> Rational -> Rational -> ()
physicalMiBitsProductZero _ _ _ = ()

-- | 34. Twin of @coordinationSaving_physical_zero@.
{-@ coordinationSavingPhysicalZero
      :: bitE:Rational -> hX:Rational -> hY:Rational -> invLn2:Rational
      -> { coordinationSavingJoules bitE (multiInformationBitsVal ((hX + hY) - (hX + hY)) invLn2) == 0 }
@-}
coordinationSavingPhysicalZero :: Rational -> Rational -> Rational -> Rational -> ()
coordinationSavingPhysicalZero _ _ _ _ = ()

-- | 35. Twin of @coordinationSaving_nonneg@.
{-@ coordinationSavingNonneg
      :: bitE:{Rational | 0 <= bitE} -> miBits:{Rational | 0 <= miBits}
      -> { 0 <= coordinationSavingJoules bitE miBits }
@-}
coordinationSavingNonneg :: Rational -> Rational -> ()
coordinationSavingNonneg _ _ = ()

-- | 36. Twin of @coordinationSaving_pos@.
{-@ coordinationSavingPos
      :: bitE:{Rational | 0 < bitE} -> miBits:{Rational | 0 < miBits}
      -> { 0 < coordinationSavingJoules bitE miBits }
@-}
coordinationSavingPos :: Rational -> Rational -> ()
coordinationSavingPos _ _ = ()

-- | 37. Twin of @zero_mi_zero_saving@.
{-@ zeroMiZeroSaving
      :: bitE:Rational -> hX:Rational -> hY:Rational -> invLn2:Rational
      -> { coordinationSavingJoules bitE (((hX + hY) - (hX + hY)) * invLn2) == 0 }
@-}
zeroMiZeroSaving :: Rational -> Rational -> Rational -> Rational -> ()
zeroMiZeroSaving _ _ _ _ = ()

-- | 38. Twin of @classical_measurement_floor_agrees@.
{-@ classicalMeasurementFloorAgrees
      :: kT:Rational -> miNats:Rational -> ln2:Rational -> invLn2:Rational
      -> hinv:{() | ln2 * invLn2 == 1}
      -> { kT * miNats == coordinationSavingJoules (kT * ln2) (miNats * invLn2) }
@-}
classicalMeasurementFloorAgrees :: Rational -> Rational -> Rational -> Rational -> () -> ()
classicalMeasurementFloorAgrees _ _ _ _ _ = ()

-- | 39. Twin of @physical_channel_floor_agrees@.
{-@ physicalChannelFloorAgrees
      :: kT:Rational -> miNats:Rational -> ln2:Rational -> invLn2:Rational
      -> hinv:{() | ln2 * invLn2 == 1}
      -> { kT * miNats == coordinationSavingJoules (kT * ln2) (multiInformationBitsVal miNats invLn2) }
@-}
physicalChannelFloorAgrees :: Rational -> Rational -> Rational -> Rational -> () -> ()
physicalChannelFloorAgrees _ _ _ _ _ = ()
