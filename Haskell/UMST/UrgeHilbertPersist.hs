-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- Twin of Lean/Urge/HilbertPersist.lean, Coq/UrgeHilbertPersist.v and Agda/UrgeHilbertPersist.agda: the
-- two-dimensional Hilbert curve of order n (umst-math manifold::hilbert d2xy and xy2d), its round trip in both
-- directions, its locality (consecutive indices name cells at Manhattan distance 1), the refusal of indices and
-- cells outside the grid, and the persist key law (the key decodes to its reduced coordinates; two sequence numbers
-- one side apart share a key). Orders, indices and coordinates are Ints whose refinements carry the Nat bounds of
-- the Lean statements; every theorem is a LiquidHaskell proof by induction on the order (checked when the cabal
-- library liquid-twins builds).
module UMST.UrgeHilbertPersist
  ( Cell (..)
  , side
  , cells
  , d2xy
  , xy2d
  , absI
  , manhattan
  , refused
  , d2xyChecked
  , xy2dChecked
  , persistKey
  , grid_pos
  , d2xy_quarters
  , d2xy_lt
  , xy2d_lt
  , d2xy_xy2d
  , xy2d_d2xy
  , d2xy_first
  , d2xy_last
  , d2xy_adjacent
  , d2xyChecked_refuses
  , xy2dChecked_refuses
  , persistKey_decodes
  , persistKey_collides
  ) where

-- | A cell of the grid.
{-@ data Cell = Cell { cellX :: Int, cellY :: Int } @-}
data Cell = Cell { cellX :: Int, cellY :: Int }
  deriving (Eq, Show)

(&&&) :: () -> () -> ()
_ &&& _ = ()

infixl 3 &&&

-- | Side of the order-n grid, 2^n.
{-@ reflect side @-}
{-@ side :: n:Nat -> {v:Int | v > 0} / [n] @-}
side :: Int -> Int
side n = if n == 0 then 1 else 2 * side (n - 1)

-- | Number of cells of the order-n grid, 4^n.
{-@ reflect cells @-}
{-@ cells :: n:Nat -> {v:Int | v > 0} / [n] @-}
cells :: Int -> Int
cells n = if n == 0 then 1 else 4 * cells (n - 1)

-- | Index to cell (umst-math d2xy).
{-@ reflect d2xy @-}
{-@ d2xy :: n:Nat -> Int -> Cell / [n] @-}
d2xy :: Int -> Int -> Cell
d2xy n d
  | n == 0 = Cell 0 0
  | d < cells (n - 1) = Cell (cellY (d2xy (n - 1) d)) (cellX (d2xy (n - 1) d))
  | d < 2 * cells (n - 1) =
      Cell (cellX (d2xy (n - 1) (d - cells (n - 1)))) (cellY (d2xy (n - 1) (d - cells (n - 1))) + side (n - 1))
  | d < 3 * cells (n - 1) =
      Cell (cellX (d2xy (n - 1) (d - 2 * cells (n - 1))) + side (n - 1))
           (cellY (d2xy (n - 1) (d - 2 * cells (n - 1))) + side (n - 1))
  | otherwise =
      Cell (side (n - 1) + (side (n - 1) - 1 - cellY (d2xy (n - 1) (d - 3 * cells (n - 1)))))
           (side (n - 1) - 1 - cellX (d2xy (n - 1) (d - 3 * cells (n - 1))))

-- | Cell to index (umst-math xy2d).
{-@ reflect xy2d @-}
{-@ xy2d :: n:Nat -> Int -> Int -> Int / [n] @-}
xy2d :: Int -> Int -> Int -> Int
xy2d n x y
  | n == 0 = 0
  | x < side (n - 1) && y < side (n - 1) = xy2d (n - 1) y x
  | x < side (n - 1) = cells (n - 1) + xy2d (n - 1) x (y - side (n - 1))
  | y < side (n - 1) =
      3 * cells (n - 1) + xy2d (n - 1) (side (n - 1) - 1 - y) (side (n - 1) - 1 - (x - side (n - 1)))
  | otherwise = 2 * cells (n - 1) + xy2d (n - 1) (x - side (n - 1)) (y - side (n - 1))

{-@ reflect absI @-}
absI :: Int -> Int
absI a = if a >= 0 then a else 0 - a

-- | Manhattan distance of two grid cells.
{-@ reflect manhattan @-}
manhattan :: Cell -> Cell -> Int
manhattan p q = absI (cellX p - cellX q) + absI (cellY p - cellY q)

-- | Whether a checked result is the refusal.
{-@ reflect refused @-}
refused :: Maybe a -> Bool
refused Nothing = True
refused (Just _) = False

-- | Checked index to cell: an index outside the grid is refused (Nothing), never sent to the origin.
{-@ reflect d2xyChecked @-}
{-@ d2xyChecked :: n:Nat -> Int -> Maybe Cell @-}
d2xyChecked :: Int -> Int -> Maybe Cell
d2xyChecked n d = if 0 <= d && d < cells n then Just (d2xy n d) else Nothing

-- | Checked cell to index: a cell outside the grid is refused (Nothing).
{-@ reflect xy2dChecked @-}
{-@ xy2dChecked :: n:Nat -> Int -> Int -> Maybe Int @-}
xy2dChecked :: Int -> Int -> Int -> Maybe Int
xy2dChecked n x y =
  if 0 <= x && x < side n && 0 <= y && y < side n then Just (xy2d n x y) else Nothing

-- | Persist key: the sequence number and the mixed grid hash reduced onto the order-bits grid, indexed by the curve.
{-@ reflect persistKey @-}
{-@ persistKey :: bits:Nat -> Nat -> Nat -> Int @-}
persistKey :: Int -> Int -> Int -> Int
persistKey bits ucrs gridMix = xy2d bits (ucrs `mod` side bits) (gridMix `mod` side bits)

-- | hilbert2.grid_pos
{-@ grid_pos :: n:Nat -> { side n > 0 && cells n > 0 } / [n] @-}
grid_pos :: Int -> ()
grid_pos n = if n == 0 then () else grid_pos (n - 1)

-- | hilbert2.quarters: on each quarter of the order-(n+1) indices the curve is the order-n curve under the
-- quadrant's swap, translations or anti-diagonal reflection and translation.
{-@ d2xy_quarters :: n:Nat -> d:Int ->
      { (d < cells n => d2xy (n + 1) d = Cell (cellY (d2xy n d)) (cellX (d2xy n d)))
     && ((cells n <= d && d < 2 * cells n) =>
           d2xy (n + 1) d = Cell (cellX (d2xy n (d - cells n))) (cellY (d2xy n (d - cells n)) + side n))
     && ((2 * cells n <= d && d < 3 * cells n) =>
           d2xy (n + 1) d = Cell (cellX (d2xy n (d - 2 * cells n)) + side n)
                                 (cellY (d2xy n (d - 2 * cells n)) + side n))
     && (3 * cells n <= d =>
           d2xy (n + 1) d = Cell (side n + (side n - 1 - cellY (d2xy n (d - 3 * cells n))))
                                 (side n - 1 - cellX (d2xy n (d - 3 * cells n)))) } @-}
d2xy_quarters :: Int -> Int -> ()
d2xy_quarters n d
  | d < cells n = ()
  | d < 2 * cells n = ()
  | d < 3 * cells n = ()
  | otherwise = ()

-- | hilbert2.d2xy_in_grid
{-@ d2xy_lt :: n:Nat -> d:{Int | 0 <= d && d < cells n} ->
      { 0 <= cellX (d2xy n d) && cellX (d2xy n d) < side n && 0 <= cellY (d2xy n d) && cellY (d2xy n d) < side n }
      / [n] @-}
d2xy_lt :: Int -> Int -> ()
d2xy_lt n d
  | n == 0 = ()
  | d < cells (n - 1) = grid_pos (n - 1) &&& d2xy_lt (n - 1) d
  | d < 2 * cells (n - 1) = grid_pos (n - 1) &&& d2xy_lt (n - 1) (d - cells (n - 1))
  | d < 3 * cells (n - 1) = grid_pos (n - 1) &&& d2xy_lt (n - 1) (d - 2 * cells (n - 1))
  | otherwise = grid_pos (n - 1) &&& d2xy_lt (n - 1) (d - 3 * cells (n - 1))

-- | hilbert2.xy2d_in_range
{-@ xy2d_lt :: n:Nat -> x:{Int | 0 <= x && x < side n} -> y:{Int | 0 <= y && y < side n} ->
      { 0 <= xy2d n x y && xy2d n x y < cells n } / [n] @-}
xy2d_lt :: Int -> Int -> Int -> ()
xy2d_lt n x y
  | n == 0 = ()
  | x < side (n - 1) && y < side (n - 1) = grid_pos (n - 1) &&& xy2d_lt (n - 1) y x
  | x < side (n - 1) = grid_pos (n - 1) &&& xy2d_lt (n - 1) x (y - side (n - 1))
  | y < side (n - 1) =
      grid_pos (n - 1) &&& xy2d_lt (n - 1) (side (n - 1) - 1 - y) (side (n - 1) - 1 - (x - side (n - 1)))
  | otherwise = grid_pos (n - 1) &&& xy2d_lt (n - 1) (x - side (n - 1)) (y - side (n - 1))

-- | hilbert2.round_trip_cell
{-@ d2xy_xy2d :: n:Nat -> x:{Int | 0 <= x && x < side n} -> y:{Int | 0 <= y && y < side n} ->
      { d2xy n (xy2d n x y) = Cell x y } / [n] @-}
d2xy_xy2d :: Int -> Int -> Int -> ()
d2xy_xy2d n x y
  | n == 0 = ()
  | x < side (n - 1) && y < side (n - 1) =
      grid_pos (n - 1) &&& xy2d_lt (n - 1) y x &&& d2xy_xy2d (n - 1) y x
  | x < side (n - 1) =
      grid_pos (n - 1) &&& xy2d_lt (n - 1) x (y - side (n - 1)) &&& d2xy_xy2d (n - 1) x (y - side (n - 1))
  | y < side (n - 1) =
      grid_pos (n - 1)
        &&& xy2d_lt (n - 1) (side (n - 1) - 1 - y) (side (n - 1) - 1 - (x - side (n - 1)))
        &&& d2xy_xy2d (n - 1) (side (n - 1) - 1 - y) (side (n - 1) - 1 - (x - side (n - 1)))
  | otherwise =
      grid_pos (n - 1)
        &&& xy2d_lt (n - 1) (x - side (n - 1)) (y - side (n - 1))
        &&& d2xy_xy2d (n - 1) (x - side (n - 1)) (y - side (n - 1))

-- | hilbert2.round_trip_index
{-@ xy2d_d2xy :: n:Nat -> d:{Int | 0 <= d && d < cells n} ->
      { xy2d n (cellX (d2xy n d)) (cellY (d2xy n d)) = d } / [n] @-}
xy2d_d2xy :: Int -> Int -> ()
xy2d_d2xy n d
  | n == 0 = ()
  | d < cells (n - 1) = grid_pos (n - 1) &&& d2xy_lt (n - 1) d &&& xy2d_d2xy (n - 1) d
  | d < 2 * cells (n - 1) =
      grid_pos (n - 1) &&& d2xy_lt (n - 1) (d - cells (n - 1)) &&& xy2d_d2xy (n - 1) (d - cells (n - 1))
  | d < 3 * cells (n - 1) =
      grid_pos (n - 1) &&& d2xy_lt (n - 1) (d - 2 * cells (n - 1)) &&& xy2d_d2xy (n - 1) (d - 2 * cells (n - 1))
  | otherwise =
      grid_pos (n - 1) &&& d2xy_lt (n - 1) (d - 3 * cells (n - 1)) &&& xy2d_d2xy (n - 1) (d - 3 * cells (n - 1))

-- | hilbert2.curve_first
{-@ d2xy_first :: n:Nat -> { d2xy n 0 = Cell 0 0 } / [n] @-}
d2xy_first :: Int -> ()
d2xy_first n = if n == 0 then () else grid_pos (n - 1) &&& d2xy_first (n - 1)

-- | hilbert2.curve_last
{-@ d2xy_last :: n:Nat -> { d2xy n (cells n - 1) = Cell (side n - 1) 0 } / [n] @-}
d2xy_last :: Int -> ()
d2xy_last n = if n == 0 then () else grid_pos (n - 1) &&& d2xy_last (n - 1)

-- | hilbert2.locality
{-@ d2xy_adjacent :: n:Nat -> d:{Int | 0 <= d && d + 1 < cells n} ->
      { manhattan (d2xy n d) (d2xy n (d + 1)) = 1 } / [n] @-}
d2xy_adjacent :: Int -> Int -> ()
d2xy_adjacent n d
  | n == 0 = ()
  | d + 1 < cells (n - 1) = grid_pos (n - 1) &&& d2xy_adjacent (n - 1) d
  | d + 1 == cells (n - 1) = grid_pos (n - 1) &&& d2xy_last (n - 1) &&& d2xy_first (n - 1)
  | d + 1 < 2 * cells (n - 1) = grid_pos (n - 1) &&& d2xy_adjacent (n - 1) (d - cells (n - 1))
  | d + 1 == 2 * cells (n - 1) = grid_pos (n - 1) &&& d2xy_last (n - 1) &&& d2xy_first (n - 1)
  | d + 1 < 3 * cells (n - 1) = grid_pos (n - 1) &&& d2xy_adjacent (n - 1) (d - 2 * cells (n - 1))
  | d + 1 == 3 * cells (n - 1) = grid_pos (n - 1) &&& d2xy_last (n - 1) &&& d2xy_first (n - 1)
  | otherwise =
      grid_pos (n - 1)
        &&& d2xy_adjacent (n - 1) (d - 3 * cells (n - 1))
        &&& d2xy_lt (n - 1) (d - 3 * cells (n - 1))
        &&& d2xy_lt (n - 1) (d - 3 * cells (n - 1) + 1)
        &&& absI_neg (cellX (d2xy (n - 1) (d - 3 * cells (n - 1))) - cellX (d2xy (n - 1) (d - 3 * cells (n - 1) + 1)))
        &&& absI_neg (cellY (d2xy (n - 1) (d - 3 * cells (n - 1))) - cellY (d2xy (n - 1) (d - 3 * cells (n - 1) + 1)))

-- | The absolute value is even.
{-@ absI_neg :: a:Int -> { absI (0 - a) = absI a } @-}
absI_neg :: Int -> ()
absI_neg a
  | a > 0 = ()
  | a == 0 = ()
  | otherwise = ()

-- | hilbert2.d2xy_refuses
{-@ d2xyChecked_refuses :: n:Nat -> d:Nat -> { refused (d2xyChecked n d) <=> cells n <= d } @-}
d2xyChecked_refuses :: Int -> Int -> ()
d2xyChecked_refuses n d
  | d < cells n = ()
  | otherwise = ()

-- | hilbert2.xy2d_refuses
{-@ xy2dChecked_refuses :: n:Nat -> x:Nat -> y:Nat ->
      { refused (xy2dChecked n x y) <=> (side n <= x || side n <= y) } @-}
xy2dChecked_refuses :: Int -> Int -> Int -> ()
xy2dChecked_refuses n x y
  | x < side n && y < side n = ()
  | otherwise = ()

-- | persist_key.decodes
{-@ persistKey_decodes :: bits:Nat -> ucrs:Nat -> gridMix:Nat ->
      { d2xy bits (persistKey bits ucrs gridMix) = Cell (ucrs mod side bits) (gridMix mod side bits) } @-}
persistKey_decodes :: Int -> Int -> Int -> ()
persistKey_decodes bits ucrs gridMix =
  grid_pos bits &&& d2xy_xy2d bits (ucrs `mod` side bits) (gridMix `mod` side bits)

-- | persist_key.collides: two sequence numbers one side apart share a key.
{-@ persistKey_collides :: bits:Nat -> ucrs:Nat -> gridMix:Nat ->
      { ucrs /= ucrs + side bits && persistKey bits ucrs gridMix = persistKey bits (ucrs + side bits) gridMix } @-}
persistKey_collides :: Int -> Int -> Int -> ()
persistKey_collides bits _ _ = grid_pos bits
