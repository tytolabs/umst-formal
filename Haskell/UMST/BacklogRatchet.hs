-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}
-- |
-- Twin of Lean/BacklogRatchet.lean, Coq/BacklogRatchet.v and Agda/BacklogRatchet.agda: the backlog ratchet of
-- worklist apply in the passive-route form, proved at the type level. Naturals are promoted Peano numerals, a
-- proposition is a type and a proof a total program: an equation is @:~:@ and @a <= b@ is 'LE', a difference @d@
-- with @a + d :~: b@. The open-cell count is the potential; a step files @f@ cells, removes @r@ open cells and
-- follows @c@ closes, conserves cells ('Conserves') and is admitted when @f <= r + c@ ('Admits'). (1) An admitted
-- step never raises the open count ('stepNonincreasing'). (2) Over a chain of admitted steps the drop of the open
-- count equals the summed dissipation ('chainDissipation'), so the final count is at most the starting one
-- ('chainNonincreasing'). (3) Two admitted steps compose to one admitted step whose counts are the sums
-- ('admitsCompose', 'conservationCompose'). A chain step carries the admission's difference @k@ itself, the
-- dissipation @r + c - f@ of the other twins, since a type-level difference needs its witness.
module UMST.BacklogRatchet
  ( Nat (..)
  , SNat (..)
  , type (+)
  , LE (..)
  , Admits
  , Conserves
  , Chain (..)
  , splus
  , chainEnd
  , chainDiss
  , stepNonincreasing
  , stepLE
  , chainDissipation
  , chainNonincreasing
  , chainLE
  , admitsCompose
  , conservationCompose
  ) where

import Data.Type.Equality ((:~:) (Refl), sym, trans)

data Nat = Z | S Nat

-- | The singleton of a promoted natural: the one value whose type is that number.
data SNat (n :: Nat) where
  SZ :: SNat 'Z
  SS :: SNat n -> SNat ('S n)

type family (a :: Nat) + (b :: Nat) :: Nat where
  'Z + b = b
  'S a + b = 'S (a + b)

infixl 6 +

-- | @a <= b@, witnessed by the difference.
data LE (a :: Nat) (b :: Nat) where
  LE :: SNat d -> (a + d) :~: b -> LE a b

-- | The ratchet's admission predicate: the filed cells are covered by the removals and the closes.
type Admits f r c = LE f (r + c)

-- | One step conserves cells.
type Conserves o o' f r c = (o' + r + c) :~: (o + f)

splus :: SNat a -> SNat b -> SNat (a + b)
splus SZ b = b
splus (SS a) b = SS (splus a b)

congL :: SNat x -> a :~: b -> (x + a) :~: (x + b)
congL _ Refl = Refl

congR :: SNat k -> a :~: b -> (a + k) :~: (b + k)
congR _ Refl = Refl

sInj :: 'S a :~: 'S b -> a :~: b
sInj Refl = Refl

plusZero :: SNat a -> (a + 'Z) :~: a
plusZero SZ = Refl
plusZero (SS a) = case plusZero a of Refl -> Refl

plusSucc :: SNat a -> SNat b -> (a + 'S b) :~: 'S (a + b)
plusSucc SZ _ = Refl
plusSucc (SS a) b = case plusSucc a b of Refl -> Refl

plusComm :: SNat a -> SNat b -> (a + b) :~: (b + a)
plusComm SZ b = sym (plusZero b)
plusComm (SS a) b = case plusComm a b of Refl -> sym (plusSucc b a)

plusAssoc :: SNat a -> SNat b -> SNat c -> (a + b + c) :~: (a + (b + c))
plusAssoc SZ _ _ = Refl
plusAssoc (SS a) b c = case plusAssoc a b c of Refl -> Refl

cancelL :: SNat c -> (c + a) :~: (c + b) -> a :~: b
cancelL SZ p = p
cancelL (SS c) p = cancelL c (sInj p)

cancelR :: SNat a -> SNat b -> SNat c -> (a + c) :~: (b + c) -> a :~: b
cancelR a b c p = cancelL c (plusComm c a `trans` p `trans` plusComm b c)

interchange :: SNat a -> SNat b -> SNat c -> SNat d -> (a + b + (c + d)) :~: (a + c + (b + d))
interchange a b c d =
  plusAssoc a b (splus c d)
    `trans` congL a (sym (plusAssoc b c d))
    `trans` congL a (congR d (plusComm b c))
    `trans` congL a (plusAssoc c b d)
    `trans` sym (plusAssoc a c (splus b d))

-- | (1) An admitted step never raises the open count: with the admission's difference @d@ (@f + d :~: r + c@), the
-- open count after plus @d@ is the open count before, so @o' <= o@ with witness @d@.
stepNonincreasing :: SNat o -> SNat o' -> SNat f -> SNat r -> SNat c -> SNat d
                  -> (f + d) :~: (r + c) -> (o' + r + c) :~: (o + f) -> (o' + d) :~: o
stepNonincreasing o o' f r c d fd hc =
  cancelR (splus o' d) o f (plusAssoc o' d f `trans` congL o' (plusComm d f) `trans` congL o' fd
                              `trans` sym (plusAssoc o' r c) `trans` hc)

-- | (1) The same as an inequality: an admitted step gives @o' <= o@.
stepLE :: SNat o -> SNat o' -> SNat f -> SNat r -> SNat c -> Admits f r c -> Conserves o o' f r c -> LE o' o
stepLE o o' f r c (LE d fd) hc = LE d (stepNonincreasing o o' f r c d fd hc)

-- | A chain of admitted, conserving steps from open count @o@ to open count @o'@ with summed dissipation @d@.
data Chain (o :: Nat) (o' :: Nat) (d :: Nat) where
  ChainRefl :: SNat o -> Chain o o 'Z
  ChainStep :: SNat o -> SNat o1 -> SNat f -> SNat r -> SNat c -> SNat k
            -> (f + k) :~: (r + c) -> Conserves o o1 f r c -> Chain o1 o2 d -> Chain o o2 (d + k)

chainEnd :: Chain o o' d -> SNat o'
chainEnd (ChainRefl o) = o
chainEnd (ChainStep _ _ _ _ _ _ _ _ ch) = chainEnd ch

chainDiss :: Chain o o' d -> SNat d
chainDiss (ChainRefl _) = SZ
chainDiss (ChainStep _ _ _ _ _ k _ _ ch) = splus (chainDiss ch) k

-- | (2) The drop of the open count over a chain equals its summed dissipation.
chainDissipation :: Chain o o' d -> (o' + d) :~: o
chainDissipation (ChainRefl o) = plusZero o
chainDissipation (ChainStep o o1 f r c k fk hc ch) =
  sym (plusAssoc (chainEnd ch) (chainDiss ch) k)
    `trans` congR k (chainDissipation ch)
    `trans` cancelR (splus o1 k) o f
              (plusAssoc o1 k f `trans` congL o1 (plusComm k f) `trans` congL o1 fk
                 `trans` sym (plusAssoc o1 r c) `trans` hc)

-- | (2) Over a chain of admitted steps the final open count is at most the starting one: the final count plus the
-- chain's summed dissipation is the starting count.
chainNonincreasing :: Chain o o' d -> (o' + d) :~: o
chainNonincreasing = chainDissipation

-- | (2) The same as an inequality.
chainLE :: Chain o o' d -> LE o' o
chainLE ch = LE (chainDiss ch) (chainDissipation ch)

-- | (3) Admission is closed under composition: the differences of two admitted steps sum to the difference of the
-- step whose counts are the sums.
admitsCompose :: SNat f1 -> SNat r1 -> SNat c1 -> SNat k1 -> SNat f2 -> SNat r2 -> SNat c2 -> SNat k2
              -> (f1 + k1) :~: (r1 + c1) -> (f2 + k2) :~: (r2 + c2)
              -> (f1 + f2 + (k1 + k2)) :~: (r1 + r2 + (c1 + c2))
admitsCompose f1 r1 c1 k1 f2 r2 c2 k2 p1 p2 =
  interchange f1 f2 k1 k2 `trans` congR (splus f2 k2) p1 `trans` congL (splus r1 c1) p2
    `trans` interchange r1 c1 r2 c2

-- | (3) Conservation composes: two conserving steps in turn are one conserving step whose counts are the sums.
conservationCompose :: SNat o0 -> SNat o1 -> SNat o2 -> SNat f1 -> SNat r1 -> SNat c1 -> SNat f2 -> SNat r2 -> SNat c2
                    -> (o1 + r1 + c1) :~: (o0 + f1) -> (o2 + r2 + c2) :~: (o1 + f2)
                    -> (o2 + (r1 + r2) + (c1 + c2)) :~: (o0 + (f1 + f2))
conservationCompose o0 o1 o2 f1 r1 c1 f2 r2 c2 h1 h2 =
  plusAssoc o2 (splus r1 r2) (splus c1 c2)
    `trans` congL o2 (interchange r1 r2 c1 c2)
    `trans` congL o2 (plusComm (splus r1 c1) (splus r2 c2))
    `trans` sym (plusAssoc o2 (splus r2 c2) (splus r1 c1))
    `trans` congR (splus r1 c1) (sym (plusAssoc o2 r2 c2))
    `trans` congR (splus r1 c1) h2
    `trans` plusAssoc o1 f2 (splus r1 c1)
    `trans` congL o1 (plusComm f2 (splus r1 c1))
    `trans` sym (plusAssoc o1 (splus r1 c1) f2)
    `trans` congR f2 (sym (plusAssoc o1 r1 c1))
    `trans` congR f2 h1
    `trans` plusAssoc o0 f1 f2
