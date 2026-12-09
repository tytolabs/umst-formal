-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | SupersessionDag (FORMAL-SUPERSESSION-DAG-MONOTONE):
-- LiquidHaskell refinement twin of Lean/SupersessionDag.lean,
-- Coq/SupersessionDag.v, and Agda/SupersessionDag.agda.

module UMST.SupersessionDag
  ( PartialStamp (..)
  , stampLe
  , acyclicStep
  , monotoneOnComparable
  , maxId
  , compensationNodeId
  , notMemId
  , compensationIsNewNode
  ) where

data PartialStamp = PartialStamp
  { psNode :: Int
  , psSeq  :: Int
  } deriving (Eq, Show)

{-@ reflect stampLe @-}
stampLe :: PartialStamp -> PartialStamp -> Bool
stampLe s1 s2 = psNode s1 == psNode s2 && psSeq s1 <= psSeq s2

-- | 1. supersession_dag.acyclic: strict rank increase forbids self-loops and 2-cycles.
{-@ acyclicStep
      :: rU:Int
      -> rV:{ Int | rU < rV }
      -> { v:() | rU /= rV && not (rV < rU) } @-}
acyclicStep :: Int -> Int -> ()
acyclicStep _ _ = ()

-- | 2. supersession_dag.monotone_on_comparable: transitivity of StampLe on comparable steps.
{-@ monotoneOnComparable
      :: s1:PartialStamp
      -> s2:{ PartialStamp | stampLe s1 s2 }
      -> s3:{ PartialStamp | stampLe s2 s3 }
      -> { v:() | stampLe s1 s3 } @-}
monotoneOnComparable :: PartialStamp -> PartialStamp -> PartialStamp -> ()
monotoneOnComparable (PartialStamp _ _) (PartialStamp _ _) (PartialStamp _ _) = ()

{-@ reflect maxId @-}
{-@ maxId :: [Nat] -> Nat @-}
maxId :: [Int] -> Int
maxId [] = 0
maxId (x : xs)
  | x >= maxId xs = x
  | otherwise     = maxId xs

{-@ reflect compensationNodeId @-}
{-@ compensationNodeId :: [Nat] -> Nat @-}
compensationNodeId :: [Int] -> Int
compensationNodeId xs = maxId xs + 1

{-@ reflect notMemId @-}
notMemId :: Int -> [Int] -> Bool
notMemId _ []       = True
notMemId y (x : xs) = y /= x && notMemId y xs

{-@ gtMaxNotMem
      :: xs:[Nat]
      -> y:{ Int | y > maxId xs }
      -> { v:() | notMemId y xs } @-}
gtMaxNotMem :: [Int] -> Int -> ()
gtMaxNotMem [] _       = ()
gtMaxNotMem (x : xs) y
  | x >= maxId xs = gtMaxNotMem xs y
  | otherwise     = gtMaxNotMem xs y

-- | 3. supersession_dag.compensation_is_new_node: compensationNodeId is strictly above
-- maxId and not present in existing.
{-@ compensationIsNewNode
      :: existing:[Nat]
      -> { v:() | compensationNodeId existing > maxId existing
               && notMemId (compensationNodeId existing) existing } @-}
compensationIsNewNode :: [Int] -> ()
compensationIsNewNode existing =
  gtMaxNotMem existing (compensationNodeId existing)
