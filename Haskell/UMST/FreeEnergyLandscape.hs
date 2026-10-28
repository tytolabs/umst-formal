-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# LANGUAGE ConstraintKinds #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE PolyKinds #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE UndecidableInstances #-}

-- | Twin of Lean/FreeEnergyLandscape.lean, Coq/FreeEnergyLandscape.v and Agda/FreeEnergyLandscape.agda.
--
-- The category of free-energy landscapes over one environment. The environment fixes the bath temperature and the
-- reference potential; a landscape is its free energy above that reference, in quanta of k_B·T. A morphism a → b
-- carries the work in, the information cost (in nats, priced at k_B·T each) and the dissipation, with the balance
-- F_a + W + I = F_b + D. Dissipation is a natural number, so the balance is the one inequality ΔF ≤ W_in + k_B·T·I
-- of the SecondLaw predicate, and a morphism that would need negative dissipation has no term.
--
-- Every law here is a term of a propositional equality type over type-level naturals: a proof checked by GHC.
module UMST.FreeEnergyLandscape
  ( N (..)
  , SN (..)
  , Plus
  , Cost (..)
  , SCost (..)
  , CPlus
  , Hom (..)
  , plusZeroR
  , plusSuccR
  , plusAssoc
  , plusComm
  , plusCancelL
  , homBalance
  , admissibleIff
  , homUphillRefused
  , idHom
  , compose
  , compIdLeft
  , compIdRight
  , compAssoc
  , tensorHom
  , tensorUnitLeft
  , tensorUnitRight
  , tensorAssoc
  , tensorSymm
  , IsStore
  , IsTrigger
  , IsEngine
  , IsHeatPump
  , IsCatalyst (..)
  , catalysedHom
  , WorkOf
  , InfoOf
  , DissOf
  , storeTriggerDual
  , loopDissipatesInput
  , Mult
  , LE (..)
  , CrossTerm
  , FormValue
  , PSD
  , transducerBound
  , propagationIff
  ) where

import Data.Type.Equality ((:~:) (..), sym, trans)

-- | Unary naturals, promoted to the kind of free energies and costs.
data N = Z | S N

-- | The singleton of a type-level natural.
data SN (n :: N) where
  SZ :: SN 'Z
  SS :: SN n -> SN ('S n)

-- | Addition of type-level naturals.
type family Plus (a :: N) (b :: N) :: N where
  Plus 'Z b = b
  Plus ('S a) b = 'S (Plus a b)

plusSN :: SN a -> SN b -> SN (Plus a b)
plusSN SZ b = b
plusSN (SS a) b = SS (plusSN a b)

congS :: (a :~: b) -> 'S a :~: 'S b
congS Refl = Refl

congPlusL :: SN c -> (a :~: b) -> Plus a c :~: Plus b c
congPlusL _ Refl = Refl

congPlusR :: SN c -> (a :~: b) -> Plus c a :~: Plus c b
congPlusR _ Refl = Refl

-- | Right unit of addition.
plusZeroR :: SN a -> Plus a 'Z :~: a
plusZeroR SZ = Refl
plusZeroR (SS a) = congS (plusZeroR a)

-- | Successor on the right.
plusSuccR :: SN a -> SN b -> Plus a ('S b) :~: 'S (Plus a b)
plusSuccR SZ _ = Refl
plusSuccR (SS a) b = congS (plusSuccR a b)

-- | Associativity of addition.
plusAssoc :: SN a -> SN b -> SN c -> Plus (Plus a b) c :~: Plus a (Plus b c)
plusAssoc SZ _ _ = Refl
plusAssoc (SS a) b c = congS (plusAssoc a b c)

-- | Commutativity of addition.
plusComm :: SN a -> SN b -> Plus a b :~: Plus b a
plusComm SZ b = sym (plusZeroR b)
plusComm (SS a) b = trans (congS (plusComm a b)) (sym (plusSuccR b a))

-- | Left cancellation of addition.
plusCancelL :: SN a -> SN x -> SN y -> (Plus a x :~: Plus a y) -> x :~: y
plusCancelL SZ _ _ r = r
plusCancelL (SS a) x y Refl = plusCancelL a x y Refl

-- (x + y) + (z + u) = (x + z) + (y + u)
swap4 :: SN x -> SN y -> SN z -> SN u -> Plus (Plus x y) (Plus z u) :~: Plus (Plus x z) (Plus y u)
swap4 x y z u =
  plusAssoc x y (plusSN z u)
    `trans` congPlusR x (sym (plusAssoc y z u))
    `trans` congPlusR x (congPlusL u (plusComm y z))
    `trans` congPlusR x (plusAssoc z y u)
    `trans` sym (plusAssoc x z (plusSN y u))

-- | The cost of a morphism: work in, information (nats) and dissipation, each in quanta of k_B·T.
data Cost = Cost N N N

-- | The singleton of a cost.
data SCost (k :: Cost) where
  SCost :: SN w -> SN i -> SN d -> SCost ('Cost w i d)

-- | Costs add under composition and under the tensor.
type family CPlus (k :: Cost) (l :: Cost) :: Cost where
  CPlus ('Cost w1 i1 d1) ('Cost w2 i2 d2) = 'Cost (Plus w1 w2) (Plus i1 i2) (Plus d1 d2)

-- | An admissible morphism between landscapes of free energies a and b: the balance a + W + I = b + D.
data Hom (a :: N) (b :: N) (k :: Cost) where
  MkHom :: SN a -> SN b -> SN w -> SN i -> SN d -> (Plus (Plus a w) i :~: Plus b d) -> Hom a b ('Cost w i d)

-- | Every morphism satisfies the one inequality of the SecondLaw predicate, witnessed by its dissipation.
homBalance :: Hom a b ('Cost w i d) -> Plus (Plus a w) i :~: Plus b d
homBalance (MkHom _ _ _ _ _ r) = r

-- | A morphism with a given cost exists exactly when its balance holds (both directions).
admissibleIff
  :: SN a -> SN b -> SN w -> SN i -> SN d
  -> ((Plus (Plus a w) i :~: Plus b d) -> Hom a b ('Cost w i d), Hom a b ('Cost w i d) -> Plus (Plus a w) i :~: Plus b d)
admissibleIff a b w i d = (MkHom a b w i d, homBalance)

noSuccAbove :: SN a -> SN n -> SN d -> (a :~: 'S (Plus (Plus a n) d)) -> 'Z :~: 'S 'Z
noSuccAbove SZ _ _ r = case r of {}
noSuccAbove (SS a) n d Refl = noSuccAbove a n d Refl

-- | A morphism that raises the free energy with no work and no information is refused: it has no term.
homUphillRefused :: SN a -> SN n -> Hom a ('S (Plus a n)) ('Cost 'Z 'Z d) -> 'Z :~: 'S 'Z
homUphillRefused a n (MkHom _ _ _ _ d r) =
  noSuccAbove a n d (sym (plusZeroR (plusSN a SZ) `trans` plusZeroR a) `trans` r)

-- | The identity morphism: no work, no information, no dissipation.
idHom :: SN a -> Hom a a ('Cost 'Z 'Z 'Z)
idHom a = MkHom a a SZ SZ SZ (trans (plusZeroR (plusSN a SZ)) (trans (plusZeroR a) (sym (plusZeroR a))))

-- | Composition: costs add (the chaining lemma of the one inequality).
compose :: Hom a b k -> Hom b c l -> Hom a c (CPlus k l)
compose (MkHom a b w1 i1 d1 h1) (MkHom _ c w2 i2 d2 h2) = MkHom a c (plusSN w1 w2) (plusSN i1 i2) (plusSN d1 d2) bal
  where
    aw1 = plusSN a w1
    bal =
      congPlusL (plusSN i1 i2) (sym (plusAssoc a w1 w2))
        `trans` swap4 aw1 w2 i1 i2
        `trans` congPlusL (plusSN w2 i2) h1
        `trans` plusAssoc b d1 (plusSN w2 i2)
        `trans` congPlusR b (plusComm d1 (plusSN w2 i2))
        `trans` sym (plusAssoc b (plusSN w2 i2) d1)
        `trans` congPlusL d1 (sym (plusAssoc b w2 i2))
        `trans` congPlusL d1 h2
        `trans` plusAssoc c d2 d1
        `trans` congPlusR c (plusComm d2 d1)

-- | Left identity: composing after the identity leaves the cost unchanged.
compIdLeft :: SCost k -> CPlus ('Cost 'Z 'Z 'Z) k :~: k
compIdLeft (SCost _ _ _) = Refl

-- | Right identity: composing before the identity leaves the cost unchanged.
compIdRight :: SCost k -> CPlus k ('Cost 'Z 'Z 'Z) :~: k
compIdRight (SCost w i d) = case (plusZeroR w, plusZeroR i, plusZeroR d) of (Refl, Refl, Refl) -> Refl

-- | Associativity of composition.
compAssoc :: SCost k -> SCost l -> SCost m -> CPlus (CPlus k l) m :~: CPlus k (CPlus l m)
compAssoc (SCost w1 i1 d1) (SCost w2 i2 d2) (SCost w3 i3 d3) =
  case (plusAssoc w1 w2 w3, plusAssoc i1 i2 i3, plusAssoc d1 d2 d3) of (Refl, Refl, Refl) -> Refl

-- | The tensor: two landscapes side by side over the shared environment; free energies and costs add.
tensorHom :: Hom a b k -> Hom a' b' k' -> Hom (Plus a a') (Plus b b') (CPlus k k')
tensorHom (MkHom a b w i d h) (MkHom a' b' w' i' d' h') =
  MkHom (plusSN a a') (plusSN b b') (plusSN w w') (plusSN i i') (plusSN d d') bal
  where
    bal =
      congPlusL (plusSN i i') (swap4 a a' w w')
        `trans` swap4 (plusSN a w) (plusSN a' w') i i'
        `trans` congPlusL (plusSN (plusSN a' w') i') h
        `trans` congPlusR (plusSN b d) h'
        `trans` swap4 b d b' d'

-- | The trivial system is a left unit of the tensor.
tensorUnitLeft :: SN a -> Plus 'Z a :~: a
tensorUnitLeft _ = Refl

-- | The trivial system is a right unit of the tensor.
tensorUnitRight :: SN a -> Plus a 'Z :~: a
tensorUnitRight = plusZeroR

-- | The tensor is associative.
tensorAssoc :: SN a -> SN b -> SN c -> Plus (Plus a b) c :~: Plus a (Plus b c)
tensorAssoc = plusAssoc

-- | The tensor is symmetric.
tensorSymm :: SN a -> SN b -> Plus a b :~: Plus b a
tensorSymm = plusComm

-- | The work of a cost.
type family WorkOf (k :: Cost) :: N where
  WorkOf ('Cost w i d) = w

-- | The information of a cost.
type family InfoOf (k :: Cost) :: N where
  InfoOf ('Cost w i d) = i

-- | The dissipation of a cost.
type family DissOf (k :: Cost) :: N where
  DissOf ('Cost w i d) = d

-- | A store: a morphism a → b of cost k that releases n + 1 quanta of free energy with no work and no information.
type IsStore (a :: N) (b :: N) (n :: N) (k :: Cost) = (WorkOf k ~ 'Z, InfoOf k ~ 'Z, a ~ Plus b ('S n))

-- | A trigger: a morphism a → b that raises the free energy by n + 1 quanta, paid by work or information.
type IsTrigger (a :: N) (b :: N) (n :: N) = (b ~ Plus a ('S n))

-- | An engine: a cycle a → a driven by j + 1 nats of information.
type IsEngine (a :: N) (b :: N) (j :: N) (k :: Cost) = (a ~ b, InfoOf k ~ 'S j)

-- | A heat pump: a cycle a → a driven by j + 1 quanta of work.
type IsHeatPump (a :: N) (b :: N) (j :: N) (k :: Cost) = (a ~ b, WorkOf k ~ 'S j)

-- | A catalyst c: a morphism on c ⊗ x that is the tensor of the identity on c with a morphism m on x.
data IsCatalyst (c :: N) (x :: N) (y :: N) (k :: Cost) where
  Catalysed :: SN c -> Hom x y k -> IsCatalyst c x y k

-- | The morphism a catalyst witness stands for: the identity on c beside m, of the cost of m.
catalysedHom :: IsCatalyst c x y k -> Hom (Plus c x) (Plus c y) (CPlus ('Cost 'Z 'Z 'Z) k)
catalysedHom (Catalysed c m) = tensorHom (idHom c) m

-- | Dual pair (store and trigger, the opposite morphism): the morphism back up a released step pays the released
-- free energy and its own dissipation: a + D' = b + W' + I' for every g : b → a.
storeTriggerDual :: Hom b a ('Cost w i d) -> Plus (Plus b w) i :~: Plus a d
storeTriggerDual = homBalance

-- | Hysteresis (S12): around a closed loop a → b → a the input is dissipated exactly, W + I = D.
loopDissipatesInput :: Hom a b k -> Hom b a l -> Plus (WorkOf (CPlus k l)) (InfoOf (CPlus k l)) :~: DissOf (CPlus k l)
loopDissipatesInput f@(MkHom _ _ _ _ _ _) g@(MkHom _ _ _ _ _ _) = case compose f g of
  MkHom a _ w i d r -> plusCancelL a (plusSN w i) d (sym (plusAssoc a w i) `trans` r)

-- ---------------------------------------------------------------------------------------------------------------
-- Transducer bound (S11) and propagation (S13)

-- | Multiplication of type-level naturals.
type family Mult (a :: N) (b :: N) :: N where
  Mult 'Z b = 'Z
  Mult ('S a) b = Plus b (Mult a b)

multSN :: SN a -> SN b -> SN (Mult a b)
multSN SZ _ = SZ
multSN (SS a) b = plusSN b (multSN a b)

-- | m ≤ n, witnessed by the difference d with m + d = n.
data LE (m :: N) (n :: N) where
  LeW :: SN d -> (Plus m d :~: n) -> LE m n

multZeroR :: SN a -> Mult a 'Z :~: 'Z
multZeroR SZ = Refl
multZeroR (SS a) = multZeroR a

multSuccR :: SN a -> SN b -> Mult a ('S b) :~: Plus a (Mult a b)
multSuccR SZ _ = Refl
multSuccR (SS a) b =
  congS
    ( congPlusR b (multSuccR a b)
        `trans` sym (plusAssoc b a (multSN a b))
        `trans` congPlusL (multSN a b) (plusComm b a)
        `trans` plusAssoc a b (multSN a b)
    )

multComm :: SN a -> SN b -> Mult a b :~: Mult b a
multComm SZ b = sym (multZeroR b)
multComm (SS a) b = congPlusR b (multComm a b) `trans` sym (multSuccR b a)

multDistribR :: SN a -> SN b -> SN c -> Mult (Plus a b) c :~: Plus (Mult a c) (Mult b c)
multDistribR SZ _ _ = Refl
multDistribR (SS a) b c =
  congPlusR c (multDistribR a b c) `trans` sym (plusAssoc c (multSN a c) (multSN b c))

multDistribL :: SN a -> SN b -> SN c -> Mult a (Plus b c) :~: Plus (Mult a b) (Mult a c)
multDistribL a b c =
  multComm a (plusSN b c)
    `trans` multDistribR b c a
    `trans` congPlusL (multSN c a) (multComm b a)
    `trans` congPlusR (multSN a b) (multComm c a)

multAssoc :: SN a -> SN b -> SN c -> Mult (Mult a b) c :~: Mult a (Mult b c)
multAssoc SZ _ _ = Refl
multAssoc (SS a) b c = multDistribR b (multSN a b) c `trans` congPlusR (multSN b c) (multAssoc a b c)

-- Either u ≤ v, or u = v + (e + 1).
data SomeAbove (u :: N) (v :: N) where
  Above :: SN e -> (u :~: Plus v ('S e)) -> SomeAbove u v

compareN :: SN u -> SN v -> Either (LE u v) (SomeAbove u v)
compareN SZ v = Left (LeW v Refl)
compareN (SS u) SZ = Right (Above u Refl)
compareN (SS u) (SS v) = case compareN u v of
  Left (LeW d r) -> Left (LeW d (congS r))
  Right (Above e r) -> Right (Above e (congS r))

-- (a + (e + 1)) + d = a has no solution.
noOverflow :: SN a -> SN e -> SN d -> (Plus (Plus a ('S e)) d :~: a) -> 'Z :~: 'S 'Z
noOverflow SZ _ _ r = case r of {}
noOverflow (SS a) e d Refl = noOverflow a e d Refl

-- Cancelling a positive factor: (a + 1)·u ≤ (a + 1)·v gives u ≤ v.
multCancelLE :: SN a -> SN u -> SN v -> LE (Mult ('S a) u) (Mult ('S a) v) -> LE u v
multCancelLE a u v (LeW d r) = case compareN u v of
  Left le -> le
  Right (Above e Refl) ->
    case noOverflow (multSN (SS a) v) (plusSN e (multSN a (SS e))) d
           (congPlusL d (sym (multDistribL (SS a) v (SS e))) `trans` r) of {}

-- | The cross term 2·c·x·y of the two-form at (x, y).
type CrossTerm (c :: N) (x :: N) (y :: N) = Mult x (Mult y (Plus c c))

-- | The value a·x² + b·y² of the diagonal of the two-form at (x, y).
type FormValue (a :: N) (b :: N) (x :: N) (y :: N) = Plus (Mult a (Mult x x)) (Mult b (Mult y y))

-- | A positive semidefinite two-form [[a, c], [c, b]] on naturals: 2·c·x·y ≤ a·x² + b·y² at every (x, y).
type PSD (a :: N) (b :: N) (c :: N) = forall x y. SN x -> SN y -> LE (CrossTerm c x y) (FormValue a b x y)

congMultL :: SN z -> (x :~: y) -> Mult x z :~: Mult y z
congMultL _ Refl = Refl

congMultR :: SN z -> (x :~: y) -> Mult z x :~: Mult z y
congMultR _ Refl = Refl

-- c·(a·(c + c)) = a·(c·c) + a·(c·c)
crossAtCA :: SN a -> SN c -> Mult c (Mult a (Plus c c)) :~: Plus (Mult a (Mult c c)) (Mult a (Mult c c))
crossAtCA a c =
  lhs `trans` congPlusL cac term `trans` congPlusR p term
  where
    ac = multSN a c
    cac = multSN c ac
    p = multSN a (multSN c c)
    lhs = congMultR c (multDistribL a c c) `trans` multDistribL c ac ac
    term = sym (multAssoc c a c) `trans` congMultL c (multComm c a) `trans` multAssoc a c c

-- | Transducer bound (S11): a positive semidefinite two-form bounds its cross coefficient, c² ≤ a·b (so the
-- coupling k² = c²/(a·b) is at most one), witnessed by the difference d with c·c + d = a·b.
transducerBound
  :: SN a -> SN b -> SN c -> PSD a b c -> (forall r. (forall d. SN d -> Plus (Mult c c) d :~: Mult a b -> r) -> r)
transducerBound SZ b SZ _ k = k (multSN SZ b) Refl
transducerBound SZ b (SS c') psd _ = case psd (SS b) (SS SZ) of
  LeW d r -> case noOverflow b e d (sym lhsEq `trans` r `trans` rhsEq) of {}
    where
      kp = plusSN (plusSN c' (SS c')) SZ
      e = plusSN kp (multSN b kp)
      inner =
        congPlusR kp (multSuccR b kp)
          `trans` sym (plusAssoc kp b (multSN b kp))
          `trans` congPlusL (multSN b kp) (plusComm kp b)
          `trans` plusAssoc b kp (multSN b kp)
      lhsEq = congS (congPlusL d inner) `trans` sym (congPlusL d (plusSuccR b e))
      rhsEq = multSuccR b SZ `trans` congPlusR b (multZeroR b) `trans` plusZeroR b
transducerBound a@(SS a') b c psd k = case psd c a of
  LeW d r ->
    let p = multSN a (multSN c c)
        q = multSN b (multSN a a)
        r' = congPlusL d (sym (crossAtCA a c)) `trans` r
        pd = cancelPlusLE p p q d r'
        qa = multComm b (multSN a a) `trans` multAssoc a a b
     in case multCancelLE a' (multSN c c) (multSN a b) (LeW d (pd `trans` qa)) of
          LeW d' r'' -> k d' r''

-- (x + y) + d = x + z gives y + d = z.
cancelPlusLE :: SN x -> SN y -> SN z -> SN d -> (Plus (Plus x y) d :~: Plus x z) -> Plus y d :~: z
cancelPlusLE x y z d r = plusCancelL x (plusSN y d) z (sym (plusAssoc x y d) `trans` r)

-- | Propagation (S13): a release front that turns a ⊗ c into b ⊗ c' with no external work or information advances
-- admissibly exactly when the trigger cost c' − c is met by the released exergy a − b: c' + b + D = a + c.
propagationIff
  :: SN a -> SN b -> SN c -> SN c' -> SN d
  -> ( (Plus (Plus c' b) d :~: Plus a c) -> Hom (Plus a c) (Plus b c') ('Cost 'Z 'Z d)
     , Hom (Plus a c) (Plus b c') ('Cost 'Z 'Z d) -> Plus (Plus c' b) d :~: Plus a c )
propagationIff a b c c' d = (forward, backward)
  where
    ac = plusSN a c
    z = plusZeroR (plusSN ac SZ) `trans` plusZeroR ac
    swapEq = congPlusL d (plusComm b c')
    forward h0 = MkHom ac (plusSN b c') SZ SZ d (z `trans` sym h0 `trans` sym swapEq)
    backward h = sym swapEq `trans` sym (homBalance h) `trans` z
