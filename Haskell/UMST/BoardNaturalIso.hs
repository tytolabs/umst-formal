-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | BoardNaturalIso (FORMAL-BOARD-NATURAL-ISO):
-- LiquidHaskell refinement twin of Lean/BoardNaturalIso.lean,
-- Coq/BoardNaturalIso.v, and Agda/BoardNaturalIso.agda.

module UMST.BoardNaturalIso
  ( BoardView (..)
  , DevView (..)
  , toBoard
  , toDev
  , mapEntries
  , mapBoard
  , mapDev
  , naturalIso
  , latest
  , latestIsProjection
  , encodeKeyed
  , decodeKeyed
  , decodeEncodeId
  , encodeDecodeOnImage
  , inducedEdge
  , edgeMapCommutes
  ) where

data BoardView a = BoardView { bvEntries :: [a] }
  deriving (Eq, Show)

data DevView a = DevView { dvEntries :: [a] }
  deriving (Eq, Show)

{-@ reflect toBoard @-}
toBoard :: DevView a -> BoardView a
toBoard (DevView xs) = BoardView xs

{-@ reflect toDev @-}
toDev :: BoardView a -> DevView a
toDev (BoardView xs) = DevView xs

{-@ reflect mapEntries @-}
mapEntries :: (a -> b) -> [a] -> [b]
mapEntries _ []       = []
mapEntries f (x : xs) = f x : mapEntries f xs

{-@ reflect mapBoard @-}
mapBoard :: (a -> b) -> BoardView a -> BoardView b
mapBoard f (BoardView xs) = BoardView (mapEntries f xs)

{-@ reflect mapDev @-}
mapDev :: (a -> b) -> DevView a -> DevView b
mapDev f (DevView xs) = DevView (mapEntries f xs)

{-@ naturalIso
      :: f:(a -> b)
      -> d:DevView a
      -> bView:BoardView a
      -> { v:() | toDev (toBoard d) == d
               && toBoard (toDev bView) == bView
               && toBoard (mapDev f d) == mapBoard f (toBoard d) } @-}
naturalIso :: (a -> b) -> DevView a -> BoardView a -> ()
naturalIso _ (DevView _) (BoardView _) = ()

{-@ reflect latest @-}
latest :: [a] -> [a]
latest []           = []
latest [x]          = [x]
latest (_ : y : ys) = latest (y : ys)

{-@ latestIsProjection
      :: h:[a]
      -> { v:() | latest (latest h) == latest h } @-}
latestIsProjection :: [a] -> ()
latestIsProjection []           = ()
latestIsProjection [_]          = ()
latestIsProjection (_ : y : ys) = latestIsProjection (y : ys)

-- | Canonical left-invertible encoding on keyed integer records (key, payload).
{-@ reflect encodeKeyed @-}
encodeKeyed :: (Int, Int) -> (Int, Int)
encodeKeyed (k, v) = (k, v + 1)

{-@ reflect decodeKeyed @-}
decodeKeyed :: (Int, Int) -> (Int, Int)
decodeKeyed (k, v) = (k, v - 1)

{-@ decodeEncodeId
      :: x:(Int, Int)
      -> { v:() | decodeKeyed (encodeKeyed x) == x } @-}
decodeEncodeId :: (Int, Int) -> ()
decodeEncodeId (_, _) = ()

{-@ encodeDecodeOnImage
      :: x:(Int, Int)
      -> y:{ (Int, Int) | y == encodeKeyed x }
      -> { v:() | encodeKeyed (decodeKeyed y) == y } @-}
encodeDecodeOnImage :: (Int, Int) -> (Int, Int) -> ()
encodeDecodeOnImage (_, _) (_, _) = ()

{-@ reflect inducedEdge @-}
inducedEdge :: ((Int, Int) -> (Int, Int)) -> (Int, Int) -> (Int, Int)
inducedEdge edgeA b = encodeKeyed (edgeA (decodeKeyed b))

{-@ edgeMapCommutes
      :: edgeA:((Int, Int) -> (Int, Int))
      -> x:(Int, Int)
      -> { v:() | inducedEdge edgeA (encodeKeyed x) == encodeKeyed (edgeA x) } @-}
edgeMapCommutes :: ((Int, Int) -> (Int, Int)) -> (Int, Int) -> ()
edgeMapCommutes _ (_, _) = ()
