{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--ple-with-undecided-guards" @-}
-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- | Haskell twin of Lean/Crypto/Collision.lean (FORMAL-CRYPTO-NO-VACUOUS-STATEMENT; DRAFT on wip/pq-fable), as a
-- LiquidHaskell proof.
--
-- crypto.collision.exists_of_card_lt: a map f from [0, m) into [0, k) with k < m has i /= j with f i == f j.
-- Representation: f is given by its image list ys = [f 0, ..., f (m-1)], so m = len ys, "f maps into [0, k)" is
-- 'allIn' k ys and "f i == v" is 'hasAt' ys i v. The Lean form (Fintype.card Hash < Fintype.card Input) and the
-- Agda form (f : Fin m -> Fin k, k < m) map to it by tabulating f over Fin m and reading Fin k as [0, k).
-- 'collisionExistsOfCardLt' is total (Liquid proves its termination on len ys) and returns a 'Witness' whose
-- refinement is the statement: 0 <= i < j < m and ys holds one value v at both i and j.
--
-- The proof mirrors Agda's pigeonhole' (any? then punchOut): either f 0 recurs at some later index ('search'), or
-- it does not, and then punching the value f 0 out of [0, k) maps the tail into [0, k-1) injectively ('punch',
-- 'allInPunch'), where the induction hypothesis gives a collision that 'pullback' carries back to the tail.
-- Arithmetic is linear throughout (no div, mod or products), over Int (measured: Integer literals in reflected
-- bodies reach z3 as the uninterpreted GHC.Num.Integer.IS 0, so no guard on them is decided; Liquid's Int is the
-- unbounded SMT int).
module UMST.Crypto.Collision
  ( Scheme (..)
  , sha3Resistance
  , Witness (..)
  , Proof
  , (&&&)
  , withProof
  , allIn
  , hasAt
  , absentFrom
  , punch
  , unpunch
  , punchList
  , search
  , lenPunch
  , allInPunch
  , pullback
  , collisionExistsOfCardLt
  ) where

import UMST.Crypto.CryptoHypothesis (Hypothesis)

data Scheme = Scheme {h :: Int -> Int, hyp :: Hypothesis}

-- | crypto.collision.from_hypothesis
sha3Resistance :: Scheme -> Hypothesis
sha3Resistance = hyp

-- | A proof term: a unit value whose refinement is the proposition proved.
type Proof = ()

-- | Two indices and the value the image list holds at both.
{-@ data Witness = Witness {wi :: Int, wj :: Int, wv :: Int} @-}
data Witness = Witness {wi :: Int, wj :: Int, wv :: Int}
  deriving (Eq, Show)

-- | The collision statement for the image list ys.
{-@ type Collision YS = {w:Witness | 0 <= wi w && wi w < wj w && wj w < len YS
                                      && hasAt YS (wi w) (wv w) && hasAt YS (wj w) (wv w)} @-}

-- | Every entry lies in [0, k): f maps into Fin k.
{-@ reflect allIn @-}
allIn :: Int -> [Int] -> Bool
allIn _ [] = True
allIn k (y : ys) = 0 <= y && y < k && allIn k ys

-- | The list holds the value v at index i (False out of range): f i == v.
{-@ reflect hasAt @-}
hasAt :: [Int] -> Int -> Int -> Bool
hasAt [] _ _ = False
hasAt (x : xs) i v = if i == 0 then x == v else hasAt xs (i - 1) v

-- | The value y occurs nowhere in the list.
{-@ reflect absentFrom @-}
absentFrom :: Int -> [Int] -> Bool
absentFrom _ [] = True
absentFrom y (x : xs) = x /= y && absentFrom y xs

-- | Agda punchOut on values: [0, k) minus y onto [0, k-1).
{-@ reflect punch @-}
punch :: Int -> Int -> Int
punch y z = if z < y then z else z - 1

-- | The inverse of 'punch' away from y (Agda punchIn).
{-@ reflect unpunch @-}
unpunch :: Int -> Int -> Int
unpunch y z = if z < y then z else z + 1

{-@ reflect punchList @-}
punchList :: Int -> [Int] -> [Int]
punchList _ [] = []
punchList y (z : zs) = punch y z : punchList y zs

-- | Agda any?: either y is absent from xs, or an index where xs holds y.
{-@ search :: y:Int -> xs:[Int]
      -> Either {u:Proof | absentFrom y xs} {j:Int | 0 <= j && j < len xs && hasAt xs j y} @-}
search :: Int -> [Int] -> Either Proof Int
search _ [] = Left ()
search y (x : xs)
  | x == y = Right 0
  | otherwise = case search y xs of
      Left u -> Left u
      Right j -> Right (j + 1)

{-@ lenPunch :: y:Int -> xs:[Int] -> {len (punchList y xs) == len xs} @-}
lenPunch :: Int -> [Int] -> Proof
lenPunch _ [] = ()
lenPunch y (_ : zs) = lenPunch y zs

-- | Punching y out maps a y-free list in [0, k) into [0, k-1).
{-@ allInPunch :: k:Int -> y:{Int | 0 <= y && y < k}
      -> xs:{[Int] | allIn k xs && absentFrom y xs} -> {allIn (k - 1) (punchList y xs)} @-}
allInPunch :: Int -> Int -> [Int] -> Proof
allInPunch _ _ [] = ()
allInPunch k y (_ : zs) = allInPunch k y zs

-- | Agda punchOut-injective: a value the punched list holds at i is the punch of the value xs holds at i.
{-@ pullback :: y:Int -> xs:{[Int] | absentFrom y xs} -> i:Int
      -> v:{Int | hasAt (punchList y xs) i v} -> {hasAt xs i (unpunch y v)} @-}
pullback :: Int -> [Int] -> Int -> Int -> Proof
pullback _ [] _ _ = ()
pullback y (_ : zs) i v = if i == 0 then () else pullback y zs (i - 1) v

-- | Ex falso: the argument's refinement is false, so Liquid checks every call site is unreachable.
{-@ exFalso :: {u:Proof | false} -> Witness @-}
exFalso :: Proof -> Witness
exFalso () = Witness 0 0 0

-- | Conjunction of two proof terms.
{-@ (&&&) :: p:Proof -> q:Proof -> {v:Proof | true} @-}
(&&&) :: Proof -> Proof -> Proof
_ &&& _ = ()

-- | x, carrying the refinement of the proof term p into the context.
{-@ withProof :: x:a -> p:Proof -> {v:a | v == x} @-}
withProof :: a -> Proof -> a
withProof x _ = x

-- | crypto.collision.exists_of_card_lt (pigeonhole): an image list of length m > k in [0, k) has a collision.
{-@ collisionExistsOfCardLt :: k:{Int | 0 <= k} -> ys:{[Int] | allIn k ys && k < len ys}
      -> Collision ys / [len ys] @-}
collisionExistsOfCardLt :: Int -> [Int] -> Witness
collisionExistsOfCardLt _ [] = exFalso ()
collisionExistsOfCardLt k (y : rest) = case search y rest of
  Right j -> Witness 0 (j + 1) y
  Left u ->
    let rest' = punchList y rest `withProof` (lenPunch y rest &&& allInPunch k y (rest `withProof` u))
        w = collisionExistsOfCardLt (k - 1) rest'
        back = pullback y (rest `withProof` u) (wi w) (wv w) &&& pullback y (rest `withProof` u) (wj w) (wv w)
     in Witness (wi w + 1) (wj w + 1) (unpunch y (wv w)) `withProof` back
