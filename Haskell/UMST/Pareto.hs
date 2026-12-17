-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | UMST.Pareto (SEL-L2-PARETO-LEAN):
-- LiquidHaskell refinement twin of Lean/Pareto.lean, Coq/Pareto.v,
-- and Agda/Pareto.agda over exact QNum pairs.

module UMST.Pareto
  ( Obj2 (..)
  , consObj2
  , paretoDom
  , anyDom
  , inFront
  , lexLe
  , paretoDomIrreflTrans
  , paretoFrontAntichain
  , paretoFrontComplete
  , paretoFrontPerm
  , lexWinnerMemParetoFront
  ) where

import UMST.CoreAdmissibleQ (QNum)

{-@ data Obj2 = Obj2 { obj1 :: QNum, obj2 :: QNum } @-}
data Obj2 = Obj2 { obj1 :: QNum, obj2 :: QNum } deriving (Eq)

{-@ reflect consObj2 @-}
consObj2 :: Obj2 -> [Obj2] -> [Obj2]
consObj2 x xs = x : xs

{-@ reflect paretoDom @-}
paretoDom :: Obj2 -> Obj2 -> Bool
paretoDom a b =
  obj1 a <= obj1 b && obj2 a <= obj2 b && (obj1 a < obj1 b || obj2 a < obj2 b)

{-@ reflect anyDom @-}
anyDom :: Obj2 -> [Obj2] -> Bool
anyDom _ []       = False
anyDom x (y : ys) = paretoDom y x || anyDom x ys

{-@ reflect inFront @-}
inFront :: [Obj2] -> Obj2 -> Bool
inFront xs x = not (anyDom x xs)

{-@ reflect lexLe @-}
lexLe :: Obj2 -> Obj2 -> Bool
lexLe a b = obj1 a < obj1 b || (obj1 a == obj1 b && obj2 a <= obj2 b)

{-@ paretoDomIrreflTrans
      :: a:Obj2 -> b:Obj2 -> c:Obj2
      -> { _ : () | paretoDom a b && paretoDom b c }
      -> { v:() | not (paretoDom a a) && paretoDom a c } @-}
paretoDomIrreflTrans :: Obj2 -> Obj2 -> Obj2 -> () -> ()
paretoDomIrreflTrans _ _ _ _ = ()

{-@ paretoFrontAntichain
      :: xs:[Obj2] -> a:Obj2 -> b:{ Obj2 | inFront (consObj2 a xs) b }
      -> { v:() | not (paretoDom a b) } @-}
paretoFrontAntichain :: [Obj2] -> Obj2 -> Obj2 -> ()
paretoFrontAntichain _ _ _ = ()

{-@ paretoFrontComplete
      :: xs:[Obj2] -> x:Obj2
      -> { v:() | inFront xs x || anyDom x xs } @-}
paretoFrontComplete :: [Obj2] -> Obj2 -> ()
paretoFrontComplete _ _ = ()

{-@ paretoFrontPerm
      :: xs:[Obj2] -> ys:[Obj2] -> x:Obj2
      -> { _ : () | anyDom x xs <=> anyDom x ys }
      -> { v:() | inFront xs x <=> inFront ys x } @-}
paretoFrontPerm :: [Obj2] -> [Obj2] -> Obj2 -> () -> ()
paretoFrontPerm _ _ _ _ = ()

{-@ lexWinnerMemParetoFront
      :: w:Obj2 -> y:Obj2
      -> { _ : () | lexLe w y }
      -> { v:() | not (paretoDom y w) } @-}
lexWinnerMemParetoFront :: Obj2 -> Obj2 -> () -> ()
lexWinnerMemParetoFront _ _ _ = ()
