-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- |
-- The stiffnesses of a sandwich panel on exact rationals; twin of Lean/Composite/Sandwich.lean,
-- Coq/Composite/Sandwich.v and Agda/Composite/Sandwich.agda. test/SandwichProps.hs decides the statements on random
-- panels: the face integral and the shear energy equivalent are Definitions (no SecondLaw case in their statements),
-- the signs of D and S and the convexity of the elastic energy are Bounds by SecondLaw.
module Composite.Sandwich
  ( antiderivSq
  , bendingRigidity
  , shearStiffness
  , psi
  ) where

-- | The antiderivative z^3 / 3 of z^2.
antiderivSq :: Rational -> Rational
antiderivSq z = z ^ (3 :: Int) / 3

-- | Bending rigidity per unit width of two faces of thickness @t@ and modulus @e@ at distance @d@ between centres.
bendingRigidity :: Rational -> Rational -> Rational -> Rational
bendingRigidity e t d = e * t * d ^ (2 :: Int) / 2 + e * t ^ (3 :: Int) / 6

-- | Shear stiffness per unit width of a core of thickness @tc@ and shear modulus @g@ between faces @d@ apart.
shearStiffness :: Rational -> Rational -> Rational -> Rational
shearStiffness g d tc = g * d ^ (2 :: Int) / tc

-- | The elastic energy of curvature @k@ and shear strain @gam@: 1/2 D k^2 + 1/2 S gam^2.
psi :: Rational -> Rational -> Rational -> Rational -> Rational
psi dd ss k gam = 1 / 2 * dd * k ^ (2 :: Int) + 1 / 2 * ss * gam ^ (2 :: Int)
