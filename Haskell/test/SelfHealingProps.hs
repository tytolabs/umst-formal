-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- |
-- Properties of "SelfHealingLaws" (FORMAL-DEFECT-CLASS-STAYS-GATED): a gated defect class stays gated, a recurrence
-- refutes the gate, and a repair spends the enclosed Landauer floor, decided on random gates, streams and spends.
module SelfHealingProps
  ( prop_gated_class_stays_gated
  , prop_recurrence_refutes_gate
  , prop_recurrence_in_history_refutes_gate
  , prop_repair_spend_ge_enclosure
  , prop_repairs_compose_spend
  , selfHealingProps
  ) where

import Test.QuickCheck
import SelfHealingLaws
import UnfoldTermination (floorLower, ln2Lower)

-- | Events are the integers 0..9; a gate or a class is a table over them.
universe :: [Int]
universe = [0 .. 9]

genTable :: Gen [Bool]
genTable = vectorOf 10 arbitrary

at :: [Bool] -> Int -> Bool
at t e = t !! e

genStream :: Gen [Int]
genStream = listOf (choose (0, 9))

-- | A class gate that refuses every instance of the class, and may refuse more.
genRefusing :: [Bool] -> Gen [Bool]
genRefusing d = zipWith (\inClass extra -> not inClass && extra) d <$> genTable

-- | Twin of gated_class_stays_gated: events grown from a clean history carry no instance.
prop_gated_class_stays_gated :: Property
prop_gated_class_stays_gated = forAll genTable $ \d -> forAll genTable $ \base -> forAll (genRefusing d) $ \g ->
  forAll genStream $ \stream ->
    let clean = filter (not . at d) [0, 3, 7]
        history = grow (at base) (at g) clean stream
    in refusesClass universe (at g) (at d) && defects (at d) history == 0

-- | Twin of recurrence_refutes_gate: an admitted instance means the class gate does not refuse every instance.
prop_recurrence_refutes_gate :: Property
prop_recurrence_refutes_gate = forAll genTable $ \d -> forAll genTable $ \base -> forAll genTable $ \g ->
  forAll (choose (0, 9)) $ \e ->
    (composedAdmit (at base) (at g) e && at d e) ==> not (refusesClass universe (at g) (at d))

-- | Twin of recurrence_in_history_refutes_gate: a grown history that carries an instance refutes the gate.
prop_recurrence_in_history_refutes_gate :: Property
prop_recurrence_in_history_refutes_gate = forAll genTable $ \d -> forAll genTable $ \base -> forAll genTable $ \g ->
  forAll genStream $ \stream ->
    let history = grow (at base) (at g) [] stream
    in defects (at d) history /= 0 ==> not (refusesClass universe (at g) (at d))

genPos :: Gen Rational
genPos = do
  d <- choose (1, 12)
  n <- choose (1, 60 * d)
  pure (fromIntegral n / fromIntegral (d :: Integer))

-- | Twin of repair_spend_ge_enclosure: bits >= b and l >= ln2Lower give b kT ln2Lower <= bits kT l.
prop_repair_spend_ge_enclosure :: Property
prop_repair_spend_ge_enclosure = forAll genPos $ \kT -> forAll (choose (1, 8)) $ \b -> forAll (choose (0, 8)) $ \db ->
  forAll (choose (0, 100 :: Integer)) $ \dl ->
    let bits = b + db
        l = ln2Lower + fromInteger dl / 10000000000
    in floorLower kT b <= fromInteger bits * kT * l

-- | Twin of repairs_compose_spend: two repairs spend at least the sum of their floors, which is the floor of the
-- bits together.
prop_repairs_compose_spend :: Property
prop_repairs_compose_spend = forAll genPos $ \kT -> forAll (choose (1, 8)) $ \b1 -> forAll (choose (1, 8)) $ \b2 ->
  forAll (choose (0, 6)) $ \d1 -> forAll (choose (0, 6)) $ \d2 -> forAll (choose (0, 100 :: Integer)) $ \dl ->
    let l = ln2Lower + fromInteger dl / 10000000000
        w1 = fromInteger (b1 + d1) * kT * l
        w2 = fromInteger (b2 + d2) * kT * l
    in repairsFloor kT [b1, b2] == floorLower kT (b1 + b2) && repairsFloor kT [b1, b2] <= w1 + w2

selfHealingProps :: [(String, Property)]
selfHealingProps =
  [ ("prop_gated_class_stays_gated", prop_gated_class_stays_gated)
  , ("prop_recurrence_refutes_gate", prop_recurrence_refutes_gate)
  , ("prop_recurrence_in_history_refutes_gate", prop_recurrence_in_history_refutes_gate)
  , ("prop_repair_spend_ge_enclosure", prop_repair_spend_ge_enclosure)
  , ("prop_repairs_compose_spend", prop_repairs_compose_spend)
  ]
