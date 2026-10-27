-- SPDX-FileCopyrightText: 2026 Santhosh Shyamsundar and Santosh Prabhu Shenbagamoorthy
-- SPDX-License-Identifier: Apache-2.0
-- |
-- Conditional mutual information on finite joints; twin of Lean/ConditionalInformation.lean,
-- Coq/ConditionalInformation.v and Agda/ConditionalInformation.agda. A history (Y1, Y2) with b values of Y2 is the
-- column index y = y1 * b + y2 of a joint of X (rows) and the history (columns); the earlier record is y `div` b.
-- Entropies are Double at this test edge, so the properties in test/ConditionalInformationProps.hs allow a stated
-- rounding tolerance.
module ConditionalInformation
  ( entropy
  , jointEntropy
  , columnMarginal
  , earlierJoint
  , conditionalMutualInformation
  , withReadout
  , measurementEnergy
  ) where

import ClassicalDPI (Joint, summary)

xlogx :: Double -> Double
xlogx x = if x <= 0 then 0 else x * log x

-- | H of a distribution.
entropy :: [Double] -> Double
entropy = negate . sum . map xlogx

-- | H of a joint, over every cell.
jointEntropy :: Joint -> Double
jointEntropy = entropy . concat

-- | The column marginal of a joint.
columnMarginal :: Joint -> [Double]
columnMarginal [] = []
columnMarginal j = foldr1 (zipWith (+)) j

-- | The joint of X and the earlier record Y1, for a history of a first records by b second records.
earlierJoint :: Int -> Int -> Joint -> Joint
earlierJoint a b = summary a (`div` b)

-- | I(X; Y2 | Y1) = H(X, Y1) + H(Y1, Y2) - H(Y1) - H(X, Y1, Y2).
conditionalMutualInformation :: Int -> Int -> Joint -> Double
conditionalMutualInformation a b j =
  jointEntropy e + entropy (columnMarginal j) - entropy (columnMarginal e) - jointEntropy j
  where e = earlierJoint a b j

-- | The history (Y1, g Y1) of a joint of X and Y1: the column y1 * b + g y1 carries the column y1.
withReadout :: Int -> (Int -> Int) -> Joint -> Joint
withReadout b g = map (\row -> concat [[if y2 == g y1 then p else 0 | y2 <- [0 .. b - 1]] | (y1, p) <- zip [0 ..] row])

-- | The measurement-energy bound I * k_B T.
measurementEnergy :: Rational -> Rational -> Rational
measurementEnergy kBT i = i * kBT
