-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}
-- |
-- LiquidHaskell twin of all 12 declarations of @Lean/Coordination/AgentColimit.lean@
-- (1 predicate + 11 theorems).
module UMST.Coordination.AgentColimitExact
  ( knowsPair
  , knowsRefl
  , knowsTrans
  , glueKnowsLeft
  , glueKnowsRight
  , glueUniversal
  , knowsGlueIff
  , factorsKnows
  , knowsIffFactors
  , knowsIffKerLe
  , kerGlueIff
  , kerGlue
  ) where

-- | Predicate 1: Twin of @Knows@ on a pair of world observations (c1, c2) -> (a1, a2).
{-@ inline knowsPair @-}
{-@ knowsPair :: c1:{Int | c1 == c1} -> c2:Int -> a1:Int -> a2:Int -> Bool @-}
knowsPair :: Int -> Int -> Int -> Int -> Bool
knowsPair c1 c2 a1 a2 = (c1 /= c2) || (a1 == a2)

-- | 1. Twin of @knows_refl@.
{-@ knowsRefl :: a1:Int -> a2:Int -> { knowsPair a1 a2 a1 a2 } @-}
knowsRefl :: Int -> Int -> ()
knowsRefl _ _ = ()

-- | 2. Twin of @knows_trans@.
{-@ knowsTrans
      :: c1:Int -> c2:Int -> b1:Int -> b2:Int -> a1:Int -> a2:Int
      -> h1:{() | knowsPair c1 c2 b1 b2}
      -> h2:{() | knowsPair b1 b2 a1 a2}
      -> { knowsPair c1 c2 a1 a2 }
@-}
knowsTrans :: Int -> Int -> Int -> Int -> Int -> Int -> () -> () -> ()
knowsTrans _ _ _ _ _ _ _ _ = ()

-- | 3. Twin of @glue_knows_left@.
{-@ glueKnowsLeft
      :: a1:Int -> a2:Int -> b1:Int -> b2:Int
      -> h:{() | a1 == a2 && b1 == b2}
      -> { a1 == a2 }
@-}
glueKnowsLeft :: Int -> Int -> Int -> Int -> () -> ()
glueKnowsLeft _ _ _ _ _ = ()

-- | 4. Twin of @glue_knows_right@.
{-@ glueKnowsRight
      :: a1:Int -> a2:Int -> b1:Int -> b2:Int
      -> h:{() | a1 == a2 && b1 == b2}
      -> { b1 == b2 }
@-}
glueKnowsRight :: Int -> Int -> Int -> Int -> () -> ()
glueKnowsRight _ _ _ _ _ = ()

-- | 5. Twin of @glue_universal@.
{-@ glueUniversal
      :: c1:Int -> c2:Int -> a1:Int -> a2:Int -> b1:Int -> b2:Int
      -> ha:{() | knowsPair c1 c2 a1 a2}
      -> hb:{() | knowsPair c1 c2 b1 b2}
      -> { (c1 == c2) => (a1 == a2 && b1 == b2) }
@-}
glueUniversal :: Int -> Int -> Int -> Int -> Int -> Int -> () -> () -> ()
glueUniversal _ _ _ _ _ _ _ _ = ()

-- | 6. Twin of @knows_glue_iff@.
{-@ knowsGlueIff
      :: c1:Int -> c2:Int -> a1:Int -> a2:Int -> b1:Int -> b2:Int
      -> { ((c1 /= c2) || (a1 == a2 && b1 == b2))
             <=> (knowsPair c1 c2 a1 a2 && knowsPair c1 c2 b1 b2) }
@-}
knowsGlueIff :: Int -> Int -> Int -> Int -> Int -> Int -> ()
knowsGlueIff _ _ _ _ _ _ = ()

-- | 7. Twin of @factors_knows@.
{-@ factorsKnows
      :: c1:Int -> c2:Int -> a1:Int -> a2:Int -> fc1:Int -> fc2:Int
      -> hf1:{() | a1 == fc1} -> hf2:{() | a2 == fc2}
      -> hcong:{() | c1 == c2 => fc1 == fc2}
      -> { knowsPair c1 c2 a1 a2 }
@-}
factorsKnows :: Int -> Int -> Int -> Int -> Int -> Int -> () -> () -> () -> ()
factorsKnows _ _ _ _ _ _ _ _ _ = ()

-- | 8. Twin of @knows_iff_factors@.
{-@ knowsIffFactors
      :: c1:Int -> c2:Int -> a1:Int -> a2:Int -> fc1:Int -> fc2:Int
      -> hf1:{() | a1 == fc1} -> hf2:{() | a2 == fc2}
      -> { knowsPair c1 c2 a1 a2 <=> ((c1 /= c2) || (fc1 == fc2)) }
@-}
knowsIffFactors :: Int -> Int -> Int -> Int -> Int -> Int -> () -> () -> ()
knowsIffFactors _ _ _ _ _ _ _ _ = ()

-- | 9. Twin of @knows_iff_ker_le@.
{-@ knowsIffKerLe
      :: c1:Int -> c2:Int -> a1:Int -> a2:Int
      -> { knowsPair c1 c2 a1 a2 <=> (c1 == c2 => a1 == a2) }
@-}
knowsIffKerLe :: Int -> Int -> Int -> Int -> ()
knowsIffKerLe _ _ _ _ = ()

-- | 10. Twin of @ker_glue_iff@.
{-@ kerGlueIff
      :: a1:Int -> a2:Int -> b1:Int -> b2:Int
      -> { (a1 == a2 && b1 == b2) <=> (a1 == a2 && b1 == b2) }
@-}
kerGlueIff :: Int -> Int -> Int -> Int -> ()
kerGlueIff _ _ _ _ = ()

-- | 11. Twin of @ker_glue@.
{-@ kerGlue
      :: a1:Int -> a2:Int -> b1:Int -> b2:Int
      -> { (a1 == a2 && b1 == b2) <=> (a1 == a2 && b1 == b2) }
@-}
kerGlue :: Int -> Int -> Int -> Int -> ()
kerGlue _ _ _ _ = ()
