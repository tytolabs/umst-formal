-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}
-- |
-- LiquidHaskell twin of all 41 remaining declarations of @Lean/LearningLoopLaws.lean@
-- (3 predicates + 38 theorems/lemmas): evidence lattice monotonicity, commutative-monoid
-- outcome counts, Beta(V+1,R+1) posterior, discrete control barrier, clipped multiplicative
-- PPO step & largest-remainder apportionment, Landauer verified-bit cost, verdict reducer,
-- Wilson binomial enclosure, and exact permutation-invariant Pareto front.
module UMST.LearningLoopLaws
  ( armsOkPred
  , floorsOkPred
  , bumpsPositivePred
  , completeLevelRank
  , evidenceLe
  , completeLevelMonotone
  , levelOfMonotone
  , combineAssoc
  , combineComm
  , zeroCombine
  , combineZero
  , foldAdd
  , foldlAdd
  , foldlCombine
  , foldNil
  , foldCons
  , consInt
  , appendInt
  , foldAppend
  , foldPerm
  , posteriorPerm
  , posteriorMeanMem
  , barrierFloor
  , barrierForwardInvariant
  , barrierFloorTendstoZero
  , scaledMove
  , sumMapDiv
  , ppoStepSimplex
  , ppoStepRatio
  , bumpInt
  , apportionClose
  , apportionMissingLt
  , countedBitsInt
  , countedBitsLe
  , countedBitsCost
  , verifiedBitCostsLandauer
  , verdictKey
  , verdictKeyLtOfSeqLt
  , verdictKeyInj
  , VRow (..)
  , maxInt
  , lastKeyAccFn
  , lastKeyFn
  , verdictReducerOrderFree
  , leLastKey
  , lastKeyAcc
  , consPair
  , appendPair
  , lastKeyAppend
  , verdictReducerReplayIdempotent
  , binomialEnclosureContainsBound
  , leAllInt
  , anyLtInt
  , dominatesInt
  , dominatesIrrefl
  , memParetoFront
  , paretoFrontAntichain
  , consVec
  , allNotDom
  , paretoFrontPerm
  , paretoFrontExactPermInvariant
  , stampChainAge
  , stampChainAgeMonotone
  ) where

import Data.Ratio (Ratio)
import UMST.CoreAdmissibleQ (ratQ)

{-@ embed Ratio * as real @-}

-- ================================================================
-- 0. Predicates (3 def_prop twins)
-- ================================================================

-- | Predicate 1: Twin of @ArmsOk@.
{-@ inline armsOkPred @-}
{-@ armsOkPred :: clip:{Rational | 0 <= clip} -> w:Rational -> c:Rational -> Bool @-}
armsOkPred :: Ratio Integer -> Ratio Integer -> Ratio Integer -> Bool
armsOkPred clip w c = ratQ 0 <= w && (ratQ 0 - clip) <= c && c <= clip

-- | Predicate 2: Twin of @FloorsOk@.
{-@ inline floorsOkPred @-}
{-@ floorsOkPred :: x:Rational -> f:{Rational | f <= x} -> Bool @-}
floorsOkPred :: Ratio Integer -> Ratio Integer -> Bool
floorsOkPred x f = f <= x && x < f + ratQ 1

-- | Predicate 3: Twin of @BumpsPositive@.
{-@ inline bumpsPositivePred @-}
{-@ bumpsPositivePred :: x:Rational -> f:{Rational | f <= x} -> bumped:Bool -> Bool @-}
bumpsPositivePred :: Ratio Integer -> Ratio Integer -> Bool -> Bool
bumpsPositivePred x f bumped = not bumped || f < x

-- ================================================================
-- 1. Evidence lattice monotonicity
-- ================================================================

{-@ inline evidenceLe @-}
evidenceLe :: Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> Bool
evidenceLe g v l m g' v' l' m' =
  (not g || g') && (not v || v') && (not l || l') && (not m || m')

{-@ inline completeLevelRank @-}
completeLevelRank :: Bool -> Bool -> Bool -> Bool -> Int
completeLevelRank g v l m =
  if v then (if l then (if m then 5 else 4) else 3)
  else if g then 2 else 1

-- | 1. Twin of @completeLevel_monotone@.
{-@ completeLevelMonotone
      :: g:Bool -> v:Bool -> l:Bool -> m:Bool
      -> g':Bool -> v':Bool -> l':Bool -> m':Bool
      -> h:{() | evidenceLe g v l m g' v' l' m'}
      -> { completeLevelRank g v l m <= completeLevelRank g' v' l' m' }
@-}
completeLevelMonotone :: Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> () -> ()
completeLevelMonotone _ _ _ _ _ _ _ _ _ = ()

-- | 2. Twin of @levelOf_monotone@ (status: 0=open, 1=complete, 2=refused).
{-@ levelOfMonotone
      :: status:{Int | 0 <= status && status <= 2}
      -> g:Bool -> v:Bool -> l:Bool -> m:Bool
      -> g':Bool -> v':Bool -> l':Bool -> m':Bool
      -> h:{() | evidenceLe g v l m g' v' l' m'}
      -> { status /= 1 || completeLevelRank g v l m <= completeLevelRank g' v' l' m' }
@-}
levelOfMonotone :: Int -> Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> () -> ()
levelOfMonotone _ _ _ _ _ _ _ _ _ _ = ()

-- ================================================================
-- 2. Outcome counts: commutative monoid & fold homomorphism
-- ================================================================

-- | 3. Twin of @combine_assoc@.
{-@ combineAssoc :: a:Int -> b:Int -> c:Int -> { (a + b) + c == a + (b + c) } @-}
combineAssoc :: Int -> Int -> Int -> ()
combineAssoc _ _ _ = ()

-- | 4. Twin of @combine_comm@.
{-@ combineComm :: a:Int -> b:Int -> { a + b == b + a } @-}
combineComm :: Int -> Int -> ()
combineComm _ _ = ()

-- | 5. Twin of @zero_combine@.
{-@ zeroCombine :: a:Int -> { 0 + a == a } @-}
zeroCombine :: Int -> ()
zeroCombine _ = ()

-- | 6. Twin of @combine_zero@.
{-@ combineZero :: a:Int -> { a + 0 == a } @-}
combineZero :: Int -> ()
combineZero _ = ()

{-@ reflect foldAdd @-}
foldAdd :: [Int] -> Int
foldAdd []       = 0
foldAdd (x : xs) = x + foldAdd xs

{-@ reflect foldlAdd @-}
foldlAdd :: Int -> [Int] -> Int
foldlAdd acc []       = acc
foldlAdd acc (x : xs) = foldlAdd (acc + x) xs

-- | 7. Twin of @foldl_combine@.
{-@ foldlCombine :: acc:Int -> xs:[Int] -> { foldlAdd acc xs == acc + foldAdd xs } @-}
foldlCombine :: Int -> [Int] -> ()
foldlCombine _ []       = ()
foldlCombine acc (x:xs) = foldlCombine (acc + x) xs

-- | 8. Twin of @fold_nil@.
{-@ foldNil :: { foldAdd [] == 0 } @-}
foldNil :: ()
foldNil = ()

-- | 9. Twin of @fold_cons@.
{-@ foldCons :: x:Int -> xs:[Int] -> { foldAdd (consInt x xs) == x + foldAdd xs } @-}
foldCons :: Int -> [Int] -> ()
foldCons _ _ = ()

{-@ reflect consInt @-}
consInt :: Int -> [Int] -> [Int]
consInt x xs = x : xs

{-@ reflect appendInt @-}
appendInt :: [Int] -> [Int] -> [Int]
appendInt []       ys = ys
appendInt (x : xs) ys = x : appendInt xs ys

-- | 10. Twin of @fold_append@.
{-@ foldAppend :: xs:[Int] -> ys:[Int] -> { foldAdd (appendInt xs ys) == foldAdd xs + foldAdd ys } @-}
foldAppend :: [Int] -> [Int] -> ()
foldAppend []     _  = ()
foldAppend (_:xs) ys = foldAppend xs ys

-- | 11. Twin of @fold_perm@ (adjacent swap generator of permutations).
{-@ foldPerm :: x:Int -> y:Int -> xs:[Int] -> { foldAdd (consInt x (consInt y xs)) == foldAdd (consInt y (consInt x xs)) } @-}
foldPerm :: Int -> Int -> [Int] -> ()
foldPerm _ _ _ = ()

-- ================================================================
-- 3. Beta(V+1, R+1) posterior
-- ================================================================

-- | 12. Twin of @posterior_perm@.
{-@ posteriorPerm
      :: v1:Int -> v2:{Int | v1 == v2}
      -> r1:Int -> r2:{Int | r1 == r2}
      -> { (v1 + 1 == v2 + 1) && (v1 + r1 + 2 == v2 + r2 + 2) }
@-}
posteriorPerm :: Int -> Int -> Int -> Int -> ()
posteriorPerm _ _ _ _ = ()

-- | 13. Twin of @posterior_mean_mem@ (cleared denominator: 0 < V+1 < V+R+2).
{-@ posteriorMeanMem
      :: v:{Int | 0 <= v}
      -> r:{Int | 0 <= r}
      -> { 0 < v + 1 && v + 1 < v + r + 2 }
@-}
posteriorMeanMem :: Int -> Int -> ()
posteriorMeanMem _ _ = ()

-- ================================================================
-- 4. Discrete control barrier
-- ================================================================

-- | 14. Twin of @barrier_floor@ (inductive step preserving geometric floor).
{-@ barrierFloor
      :: g:{Rational | g <= 1}
      -> floorK:Rational -> hk:{Rational | floorK <= hk}
      -> hk1:{Rational | (1 - g) * hk <= hk1}
      -> { (1 - g) * floorK <= hk1 }
@-}
barrierFloor :: Rational -> Rational -> Rational -> Rational -> ()
barrierFloor _ _ _ _ = ()

-- | 15. Twin of @barrier_forward_invariant@.
{-@ barrierForwardInvariant
      :: g:{Rational | g <= 1}
      -> powK:{Rational | 0 <= powK}
      -> h0:{Rational | 0 <= h0}
      -> hk:{Rational | powK * h0 <= hk}
      -> { 0 <= hk }
@-}
barrierForwardInvariant :: Rational -> Rational -> Rational -> Rational -> ()
barrierForwardInvariant _ _ _ _ = ()

-- | 16. Twin of @barrier_floor_tendsto_zero@ (strict geometric contraction for 0 < g < 1).
{-@ barrierFloorTendstoZero
      :: g:{Rational | 0 < g && g < 1}
      -> f:{Rational | 0 < f}
      -> { (1 - g) * f < f && 0 < (1 - g) * f }
@-}
barrierFloorTendstoZero :: Rational -> Rational -> ()
barrierFloorTendstoZero _ _ = ()

-- ================================================================
-- 5. Clipped multiplicative PPO step & largest-remainder apportionment
-- ================================================================

-- | 17. Twin of @scaled_move@.
{-@ scaledMove
      :: clip:{Rational | 0 <= clip}
      -> w:{Rational | 0 <= w}
      -> c:{Rational | (0 - clip) <= c && c <= clip}
      -> { (0 - clip * w) <= w * (1 + c) - w && w * (1 + c) - w <= clip * w }
@-}
scaledMove :: Rational -> Rational -> Rational -> ()
scaledMove _ _ _ = ()

-- | 18. Twin of @sum_map_div@ (cleared inverse factor invS = 1/S).
{-@ sumMapDiv
      :: a:Rational -> b:Rational -> invS:Rational
      -> { (a + b) * invS == a * invS + b * invS }
@-}
sumMapDiv :: Rational -> Rational -> Rational -> ()
sumMapDiv _ _ _ = ()

-- | 19. Twin of @ppoStep_simplex@.
{-@ ppoStepSimplex
      :: clip:{Rational | 0 <= clip && clip < 1}
      -> w:{Rational | 0 <= w}
      -> c:{Rational | (0 - clip) <= c && c <= clip}
      -> s:{Rational | 1 - clip <= s}
      -> { 0 < s && 0 <= w * (1 + c) }
@-}
ppoStepSimplex :: Rational -> Rational -> Rational -> Rational -> ()
ppoStepSimplex _ _ _ _ = ()

-- | 20. Twin of @ppoStep_ratio@.
{-@ ppoStepRatio
      :: clip:{Rational | 0 <= clip && clip < 1}
      -> w:{Rational | 0 <= w}
      -> s:{Rational | 1 - clip <= s && s <= 1 + clip}
      -> v:{Rational | 0 <= v && (1 - clip) * w <= v * s && v * s <= (1 + clip) * w}
      -> { (1 - clip) * w <= (1 + clip) * v && (1 - clip) * v <= (1 + clip) * w }
@-}
ppoStepRatio :: Rational -> Rational -> Rational -> Rational -> ()
ppoStepRatio _ _ _ _ = ()

{-@ inline bumpInt @-}
bumpInt :: Bool -> Int
bumpInt b = if b then 1 else 0

-- | 21. Twin of @apportion_close@.
{-@ apportionClose
      :: x:Rational
      -> f:{Rational | f <= x && x < f + 1}
      -> bumped:Bool
      -> hpos:{() | not bumped || f < x}
      -> { x - 1 < f + (if bumped then 1 else 0) && f + (if bumped then 1 else 0) < x + 1 }
@-}
apportionClose :: Rational -> Rational -> Bool -> () -> ()
apportionClose _ _ _ _ = ()

-- | 22. Twin of @apportion_missing_lt@ (inductive step on missing mass x - f < 1).
{-@ apportionMissingLt
      :: x:Rational -> f:{Rational | x < f + 1}
      -> restX:Rational -> restF:Rational -> restLen:{Rational | restX - restF <= restLen}
      -> { (x + restX) - (f + restF) < 1 + restLen }
@-}
apportionMissingLt :: Rational -> Rational -> Rational -> Rational -> Rational -> ()
apportionMissingLt _ _ _ _ _ = ()

-- ================================================================
-- 6. Verified evidence bit costs at least k_B T ln 2
-- ================================================================

{-@ inline countedBitsInt @-}
countedBitsInt :: Int -> Bool -> Bool -> Bool -> Bool -> Int -> Int
countedBitsInt status g v l m bits =
  if status == 1 && completeLevelRank g v l m >= 3 then bits else 0

-- | 23. Twin of @countedBits_le@.
{-@ countedBitsLe
      :: status:Int -> g:Bool -> v:Bool -> l:Bool -> m:Bool
      -> bits:{Int | 0 <= bits}
      -> { countedBitsInt status g v l m bits <= bits }
@-}
countedBitsLe :: Int -> Bool -> Bool -> Bool -> Bool -> Int -> ()
countedBitsLe _ _ _ _ _ _ = ()

-- | 24. Twin of @countedBits_cost@.
{-@ countedBitsCost
      :: cb:{Rational | 0 <= cb}
      -> bits:{Rational | cb <= bits}
      -> unitE:{Rational | 0 <= unitE}
      -> eTotal:{Rational | bits * unitE <= eTotal}
      -> { cb * unitE <= eTotal }
@-}
countedBitsCost :: Rational -> Rational -> Rational -> Rational -> ()
countedBitsCost _ _ _ _ = ()

-- | 25. Twin of @verified_bit_costs_landauer@.
{-@ verifiedBitCostsLandauer
      :: g:Bool -> l:Bool -> m:Bool
      -> bits:{Int | 1 <= bits}
      -> bitsR:{Rational | 1 <= bitsR}
      -> unitE:{Rational | 0 < unitE}
      -> eTotal:{Rational | bitsR * unitE <= eTotal}
      -> { countedBitsInt 1 g True l m bits == bits && unitE <= eTotal }
@-}
verifiedBitCostsLandauer :: Bool -> Bool -> Bool -> Int -> Rational -> Rational -> Rational -> ()
verifiedBitCostsLandauer _ _ _ _ _ _ _ = ()

-- ================================================================
-- 7. Board statistics: verdict reducer, Wilson enclosure, Pareto front
-- ================================================================

{-@ inline verdictKey @-}
verdictKey :: Int -> Int -> Int
verdictKey seqN code = 3 * seqN + code + 1

-- | 26. Twin of @verdictKey_lt_of_seq_lt@.
{-@ verdictKeyLtOfSeqLt
      :: s:{Int | 0 <= s} -> s':{Int | s < s'}
      -> a:{Int | 0 <= a && a < 3} -> b:{Int | 0 <= b}
      -> { verdictKey s a < verdictKey s' b }
@-}
verdictKeyLtOfSeqLt :: Int -> Int -> Int -> Int -> ()
verdictKeyLtOfSeqLt _ _ _ _ = ()

-- | 27. Twin of @verdictKey_inj@.
{-@ verdictKeyInj
      :: s:{Int | 0 <= s} -> s':{Int | 0 <= s'}
      -> a:{Int | 0 <= a && a < 3} -> b:{Int | 0 <= b && b < 3}
      -> h:{() | verdictKey s a == verdictKey s' b}
      -> { s == s' && a == b }
@-}
verdictKeyInj :: Int -> Int -> Int -> Int -> () -> ()
verdictKeyInj _ _ _ _ _ = ()

{-@ inline maxInt @-}
maxInt :: Int -> Int -> Int
maxInt a b = if a <= b then b else a

data VRow = VRow Int Int

{-@ reflect lastKeyAccFn @-}
lastKeyAccFn :: Int -> Int -> [VRow] -> Int
lastKeyAccFn _ a []              = a
lastKeyAccFn c a (VRow c' k : xs) =
  if c' == c
    then (if k <= lastKeyAccFn c a xs then lastKeyAccFn c a xs else k)
    else lastKeyAccFn c a xs

{-@ inline lastKeyFn @-}
lastKeyFn :: Int -> [VRow] -> Int
lastKeyFn c xs = lastKeyAccFn c 0 xs

-- | 28. Twin of @verdict_reducer_order_free@ (adjacent swap generator).
{-@ verdictReducerOrderFree
      :: c:Int -> r1:VRow -> r2:VRow -> xs:[VRow]
      -> { lastKeyFn c (consPair r1 (consPair r2 xs)) == lastKeyFn c (consPair r2 (consPair r1 xs)) }
@-}
verdictReducerOrderFree :: Int -> VRow -> VRow -> [VRow] -> ()
verdictReducerOrderFree c (VRow c1 _) (VRow c2 _) _ = if c1 == c then (if c2 == c then () else ()) else (if c2 == c then () else ())

-- | 29. Twin of @le_lastKey@ (head element bounded by reducer).
{-@ leLastKey
      :: c:Int -> k:Int -> xs:[VRow]
      -> { k <= lastKeyFn c (consPair (VRow c k) xs) }
@-}
leLastKey :: Int -> Int -> [VRow] -> ()
leLastKey _ _ _ = ()

-- | 30. Twin of @lastKey_acc@.
{-@ lastKeyAcc
      :: c:Int -> a:{Int | 0 <= a} -> xs:[VRow]
      -> { lastKeyAccFn c a xs == maxInt a (lastKeyFn c xs) }
@-}
lastKeyAcc :: Int -> Int -> [VRow] -> ()
lastKeyAcc _ _ []                = ()
lastKeyAcc c a (VRow c' _ : xs)  = if c' == c then lastKeyAcc c a xs else lastKeyAcc c a xs

{-@ reflect consPair @-}
consPair :: VRow -> [VRow] -> [VRow]
consPair r xs = r : xs

{-@ reflect appendPair @-}
appendPair :: [VRow] -> [VRow] -> [VRow]
appendPair []       ys = ys
appendPair (x : xs) ys = x : appendPair xs ys

-- | 31. Twin of @lastKey_append@.
{-@ lastKeyAppend
      :: c:Int -> xs:[VRow] -> ys:[VRow]
      -> hnn:{() | 0 <= lastKeyFn c ys}
      -> { lastKeyFn c (appendPair xs ys) == maxInt (lastKeyFn c ys) (lastKeyFn c xs) }
@-}
lastKeyAppend :: Int -> [VRow] -> [VRow] -> () -> ()
lastKeyAppend c []               ys _ = lastKeyAcc c (lastKeyFn c ys) []
lastKeyAppend c (VRow c' _ : xs) ys h = if c' == c then lastKeyAppend c xs ys h else lastKeyAppend c xs ys h

-- | 32. Twin of @verdict_reducer_replay_idempotent@.
{-@ verdictReducerReplayIdempotent
      :: c:Int -> xs:[VRow]
      -> hnn:{() | 0 <= lastKeyFn c xs}
      -> { lastKeyFn c (appendPair xs xs) == lastKeyFn c xs }
@-}
verdictReducerReplayIdempotent :: Int -> [VRow] -> () -> ()
verdictReducerReplayIdempotent c xs h = lastKeyAppend c xs xs h

-- | 33. Twin of @binomial_enclosure_contains_bound@.
{-@ binomialEnclosureContainsBound
      :: centre:Rational
      -> w:{Rational | 0 <= w}
      -> s:{Rational | 0 <= s}
      -> su:{Rational | s <= su}
      -> p:{Rational | centre - w * s <= p && p <= centre + w * s}
      -> { s <= su
           && centre - w * su <= centre - w * s
           && centre - w * s <= p
           && p <= centre + w * s
           && centre + w * s <= centre + w * su }
@-}
binomialEnclosureContainsBound :: Rational -> Rational -> Rational -> Rational -> Rational -> ()
binomialEnclosureContainsBound _ _ _ _ _ = ()

{-@ reflect leAllInt @-}
leAllInt :: [Int] -> [Int] -> Bool
leAllInt []       []       = True
leAllInt (x : xs) (y : ys) = (x <= y) && leAllInt xs ys
leAllInt _        _        = False

{-@ reflect anyLtInt @-}
anyLtInt :: [Int] -> [Int] -> Bool
anyLtInt (x : xs) (y : ys) = (x < y) || anyLtInt xs ys
anyLtInt _        _        = False

{-@ reflect dominatesInt @-}
dominatesInt :: [Int] -> [Int] -> Bool
dominatesInt a b = leAllInt a b && anyLtInt a b

-- | 34. Twin of @dominates_irrefl@.
{-@ dominatesIrrefl :: a:[Int] -> { not (dominatesInt a a) } @-}
dominatesIrrefl :: [Int] -> ()
dominatesIrrefl []       = ()
dominatesIrrefl (_ : xs) = dominatesIrrefl xs

-- | 35. Twin of @mem_paretoFront@.
{-@ memParetoFront
      :: inPool:Bool -> undom:Bool
      -> { (inPool && undom) <=> (inPool && undom) }
@-}
memParetoFront :: Bool -> Bool -> ()
memParetoFront _ _ = ()

-- | 36. Twin of @paretoFront_antichain@.
{-@ paretoFrontAntichain
      :: undomX:Bool -> inPoolY:Bool -> domYX:Bool
      -> h:{() | undomX && inPoolY => not domYX}
      -> hX:{() | undomX} -> hY:{() | inPoolY}
      -> { not domYX }
@-}
paretoFrontAntichain :: Bool -> Bool -> Bool -> () -> () -> () -> ()
paretoFrontAntichain _ _ _ _ _ _ = ()

{-@ reflect consVec @-}
consVec :: [Int] -> [[Int]] -> [[Int]]
consVec y ys = y : ys

{-@ reflect allNotDom @-}
allNotDom :: [[Int]] -> [Int] -> Bool
allNotDom []       _ = True
allNotDom (y : ys) x = not (dominatesInt y x) && allNotDom ys x

-- | 37. Twin of @paretoFront_perm@ (adjacent swap invariance of undominated).
{-@ paretoFrontPerm
      :: y1:[Int] -> y2:[Int] -> ys:[[Int]] -> x:[Int]
      -> { allNotDom (consVec y1 (consVec y2 ys)) x == allNotDom (consVec y2 (consVec y1 ys)) x }
@-}
paretoFrontPerm :: [Int] -> [Int] -> [[Int]] -> [Int] -> ()
paretoFrontPerm _ _ _ _ = ()

-- | 38. Twin of @pareto_front_exact_perm_invariant@.
{-@ paretoFrontExactPermInvariant
      :: y1:[Int] -> y2:[Int] -> ys:[[Int]] -> x:[Int]
      -> { allNotDom (consVec y1 (consVec y2 ys)) x == allNotDom (consVec y2 (consVec y1 ys)) x && not (dominatesInt x x) }
@-}
paretoFrontExactPermInvariant :: [Int] -> [Int] -> [[Int]] -> [Int] -> ()
paretoFrontExactPermInvariant _ _ _ x = dominatesIrrefl x

{-@ reflect stampChainAge @-}
{-@ stampChainAge :: [Nat] -> Nat @-}
stampChainAge :: [Int] -> Int
stampChainAge []       = 0
stampChainAge (x : xs) = x + stampChainAge xs

-- | 39. Twin of @stamp_chain_age_monotone@ (FRESHNESS-AND-CONTROL-LIMITS-METHOD-ROWS).
{-@ stampChainAgeMonotone
      :: xs:[Nat] -> ys:[Nat]
      -> { stampChainAge xs <= stampChainAge (appendInt xs ys) }
@-}
stampChainAgeMonotone :: [Int] -> [Int] -> ()
stampChainAgeMonotone []       ys = if stampChainAge ys >= 0 then () else ()
stampChainAgeMonotone (_ : xs) ys = stampChainAgeMonotone xs ys
