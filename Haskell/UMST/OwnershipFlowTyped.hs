-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE PolyKinds #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE UndecidableInstances #-}
-- |
-- Type-level twin of the labelled lambda calculus of Lean/OwnershipFlow.lean (noninterference_lambda),
-- Coq/OwnershipFlow.v and the module Lambda of Agda/OwnershipFlow.agda, after Abadi, Banerjee, Heintze and Riecke,
-- A core calculus of dependency, POPL 1999. GHC checks the proof: the theorem is a total function whose result type
-- is a propositional equality (:~:) between two type-level evaluations.
--
-- Encoding. Owners are promoted Peano naturals with a decidable equality EqN (a closed type family) and its
-- singleton decision; the lattice Own is promoted (KBg below one atom KFg c per owner below KConflict) and its join
-- is the closed type family Join. The order is the GADT Le, sound for Join (leJoin: Le a b gives Join a b :~: b).
-- Terms are promoted untyped de Bruijn terms; a labelling derivation Lab g t s l is a GADT indexed by the context
-- g of (shape, label) entries, the term t, its shape s and its label l, with the rules of the Agda relation Lab
-- (an abstraction is labelled KBg, an application joins the latent label with the function label, and
-- subsumption). Values are promoted naturals, pairs and closures; evaluation is the type family Eval with closure
-- application Apply (call by value over environments that are type-level lists). The logical relation VRel is a
-- GADT over shapes whose function case is a rank-2 field, mirroring the Agda VRel; the fundamental lemma is a total
-- function by recursion on the labelling derivation.
--
-- Scope: the calculus of the Agda module Lambda (variables, literals, add, pairs, projections, a zero test,
-- abstraction, application and subsumption), over the full lattice with owner atoms. Eval is a type family, so GHC
-- reduces it only on concrete indices and does not check its termination (the proof never needs a reduction past
-- one closure application); on an ill-shaped term it is stuck, and the theorem applies it only to terms with a
-- labelling derivation. The first environment is a heterogeneous list of ground value singletons; the second need
-- not be well shaped at variables above l.
module UMST.OwnershipFlowTyped where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (..))

-- ---------------------------------------------------------------------------------------------------------------
-- Owners and the lattice.
-- ---------------------------------------------------------------------------------------------------------------

-- | Peano naturals: owner atoms, literals and de Bruijn indices.
data N = Z | S N

data SN (n :: N) where
  SZ :: SN 'Z
  SS :: SN n -> SN ('S n)

type family EqN (a :: N) (b :: N) :: Bool where
  EqN 'Z 'Z = 'True
  EqN ('S a) ('S b) = EqN a b
  EqN 'Z ('S b) = 'False
  EqN ('S a) 'Z = 'False

eqNRefl :: SN a -> EqN a a :~: 'True
eqNRefl SZ = Refl
eqNRefl (SS a) = eqNRefl a

eqNSym :: SN a -> SN b -> EqN a b :~: EqN b a
eqNSym SZ SZ = Refl
eqNSym SZ (SS _) = Refl
eqNSym (SS _) SZ = Refl
eqNSym (SS a) (SS b) = eqNSym a b

-- | The decision of owner equality: equal owners with EqN True, or EqN False.
data DecN (a :: N) (b :: N) where
  Same :: DecN a a
  Differ :: EqN a b :~: 'False -> DecN a b

decN :: SN a -> SN b -> DecN a b
decN SZ SZ = Same
decN SZ (SS _) = Differ Refl
decN (SS _) SZ = Differ Refl
decN (SS a) (SS b) = case decN a b of
  Same -> Same
  Differ Refl -> Differ Refl

-- | The ownership grade: Background, one Foreground atom per owner, and the top Conflict.
data Own = KBg | KFg N | KConflict

data SOwn (o :: Own) where
  SBg :: SOwn 'KBg
  SFg :: SN c -> SOwn ('KFg c)
  SConflict :: SOwn 'KConflict

type family JoinFg (eq :: Bool) (c :: N) :: Own where
  JoinFg 'True c = 'KFg c
  JoinFg 'False c = 'KConflict

type family Join (a :: Own) (b :: Own) :: Own where
  Join 'KBg b = b
  Join ('KFg c) 'KBg = 'KFg c
  Join ('KFg c) ('KFg d) = JoinFg (EqN c d) c
  Join ('KFg c) 'KConflict = 'KConflict
  Join 'KConflict b = 'KConflict

sJoin :: SOwn a -> SOwn b -> SOwn (Join a b)
sJoin SBg b = b
sJoin (SFg c) SBg = SFg c
sJoin (SFg c) (SFg d) = case decN c d of
  Same -> case eqNRefl c of Refl -> SFg c
  Differ Refl -> SConflict
sJoin (SFg _) SConflict = SConflict
sJoin SConflict _ = SConflict

-- | own.join_idempotent at the type level.
join_idempotent_ty :: SOwn a -> Join a a :~: a
join_idempotent_ty SBg = Refl
join_idempotent_ty (SFg c) = case eqNRefl c of Refl -> Refl
join_idempotent_ty SConflict = Refl

-- | own.join_commutative at the type level.
join_commutative_ty :: SOwn a -> SOwn b -> Join a b :~: Join b a
join_commutative_ty SBg SBg = Refl
join_commutative_ty SBg (SFg _) = Refl
join_commutative_ty SBg SConflict = Refl
join_commutative_ty (SFg _) SBg = Refl
join_commutative_ty (SFg c) (SFg d) = case decN c d of
  Same -> Refl
  Differ Refl -> case eqNSym c d of Refl -> Refl
join_commutative_ty (SFg _) SConflict = Refl
join_commutative_ty SConflict SBg = Refl
join_commutative_ty SConflict (SFg _) = Refl
join_commutative_ty SConflict SConflict = Refl

-- | The ownership order: Bg is least, each atom is below itself, Conflict is greatest.
data Le (a :: Own) (b :: Own) where
  LeBg :: Le 'KBg b
  LeFg :: Le ('KFg c) ('KFg c)
  LeTop :: Le a 'KConflict

-- | The order is the join order: a <= b gives a join b = b.
leJoin :: SOwn a -> Le a b -> Join a b :~: b
leJoin _ LeBg = Refl
leJoin (SFg c) LeFg = case eqNRefl c of Refl -> Refl
leJoin SBg LeTop = Refl
leJoin (SFg _) LeTop = Refl
leJoin SConflict LeTop = Refl

leRefl :: SOwn a -> Le a a
leRefl SBg = LeBg
leRefl (SFg _) = LeFg
leRefl SConflict = LeTop

leTrans :: Le a b -> Le b c -> Le a c
leTrans LeBg _ = LeBg
leTrans LeFg h = h
leTrans LeTop LeTop = LeTop

-- | Both components of a join lie below every upper bound of the join.
data Both (p :: Type) (q :: Type) = Both p q

joinElim :: SOwn a -> SOwn b -> Le (Join a b) o -> Both (Le a o) (Le b o)
joinElim SBg _ h = Both LeBg h
joinElim (SFg _) SBg h = Both h LeBg
joinElim (SFg c) (SFg d) h = case decN c d of
  Same -> case eqNRefl c of Refl -> Both h h
  Differ Refl -> case h of LeTop -> Both LeTop LeTop
joinElim (SFg _) SConflict h = case h of LeTop -> Both LeTop LeTop
joinElim SConflict _ h = case h of LeTop -> Both LeTop LeTop

-- ---------------------------------------------------------------------------------------------------------------
-- The calculus.
-- ---------------------------------------------------------------------------------------------------------------

-- | Shapes: naturals, products, and functions carrying the argument label and the latent result label.
data Ty = TNat | TProd Ty Ty | TArr Ty Own Ty Own

-- | Terms in de Bruijn form.
data Tm = Var N | Lit N | Add Tm Tm | Pair Tm Tm | Fst Tm | Snd Tm | Ifz Tm Tm Tm | Lam Tm | App Tm Tm

-- | Values: naturals, pairs and closures over a type-level environment.
data Val = VNat N | VPair Val Val | VClo Tm [Val]

type family Plus (m :: N) (n :: N) :: N where
  Plus 'Z n = n
  Plus ('S m) n = 'S (Plus m n)

sPlus :: SN m -> SN n -> SN (Plus m n)
sPlus SZ n = n
sPlus (SS m) n = SS (sPlus m n)

type family Lookup (i :: N) (r :: [Val]) :: Val where
  Lookup 'Z (v ': r) = v
  Lookup ('S i) (v ': r) = Lookup i r

type family AddV (a :: Val) (b :: Val) :: Val where
  AddV ('VNat m) ('VNat n) = 'VNat (Plus m n)

type family FstV (a :: Val) :: Val where
  FstV ('VPair u v) = u

type family SndV (a :: Val) :: Val where
  SndV ('VPair u v) = v

type family IfzV (c :: Val) (a :: Val) (b :: Val) :: Val where
  IfzV ('VNat 'Z) a b = a
  IfzV ('VNat ('S n)) a b = b

-- | Call-by-value evaluation; an abstraction evaluates to its closure.
type family Eval (t :: Tm) (r :: [Val]) :: Val where
  Eval ('Var i) r = Lookup i r
  Eval ('Lit n) r = 'VNat n
  Eval ('Add a b) r = AddV (Eval a r) (Eval b r)
  Eval ('Pair a b) r = 'VPair (Eval a r) (Eval b r)
  Eval ('Fst a) r = FstV (Eval a r)
  Eval ('Snd a) r = SndV (Eval a r)
  Eval ('Ifz c a b) r = IfzV (Eval c r) (Eval a r) (Eval b r)
  Eval ('Lam b) r = 'VClo b r
  Eval ('App f x) r = Apply (Eval f r) (Eval x r)

type family Apply (f :: Val) (v :: Val) :: Val where
  Apply ('VClo b r) v = Eval b (v ': r)

-- | A variable of the context at index i, with its shape and label.
data VarIn (g :: [(Ty, Own)]) (i :: N) (s :: Ty) (l :: Own) where
  VZ :: VarIn ('(s, l) ': g) 'Z s l
  VS :: VarIn g i s l -> VarIn (e ': g) ('S i) s l

-- | The labelling derivation: t has shape s and label l over the context g.
data Lab (g :: [(Ty, Own)]) (t :: Tm) (s :: Ty) (l :: Own) where
  LVar :: SOwn l -> VarIn g i s l -> Lab g ('Var i) s l
  LLit :: SN n -> Lab g ('Lit n) 'TNat 'KBg
  LAdd :: Lab g a 'TNat l1 -> Lab g b 'TNat l2 -> Lab g ('Add a b) 'TNat (Join l1 l2)
  LPair :: Lab g a s1 l1 -> Lab g b s2 l2 -> Lab g ('Pair a b) ('TProd s1 s2) (Join l1 l2)
  LFst :: Lab g a ('TProd s1 s2) l -> Lab g ('Fst a) s1 l
  LSnd :: Lab g a ('TProd s1 s2) l -> Lab g ('Snd a) s2 l
  LIfz :: Lab g c 'TNat l0 -> Lab g a s l1 -> Lab g b s l2 -> Lab g ('Ifz c a b) s (Join l0 (Join l1 l2))
  LLam :: Lab ('(s1, la) ': g) b s2 lr -> Lab g ('Lam b) ('TArr s1 la s2 lr) 'KBg
  LApp ::
    SOwn lr ->
    Lab g f ('TArr s1 la s2 lr) lf ->
    Lab g x s1 lx ->
    Le lx la ->
    Lab g ('App f x) s2 (Join lr lf)
  LSub :: SOwn l' -> Lab g t s l -> Le l l' -> Lab g t s l'

labelOf :: Lab g t s l -> SOwn l
labelOf (LVar l _) = l
labelOf (LLit _) = SBg
labelOf (LAdd a b) = sJoin (labelOf a) (labelOf b)
labelOf (LPair a b) = sJoin (labelOf a) (labelOf b)
labelOf (LFst a) = labelOf a
labelOf (LSnd a) = labelOf a
labelOf (LIfz c a b) = sJoin (labelOf c) (sJoin (labelOf a) (labelOf b))
labelOf (LLam _) = SBg
labelOf (LApp lr f _ _) = sJoin lr (labelOf f)
labelOf (LSub l _ _) = l

-- ---------------------------------------------------------------------------------------------------------------
-- The logical relation and the fundamental lemma.
-- ---------------------------------------------------------------------------------------------------------------

-- | Values related at observer o and shape s: equal naturals, componentwise pairs, and functions taking related
-- arguments (when the argument label is visible) to related results (when the latent label is visible).
data VRel (o :: Own) (s :: Ty) (v :: Val) (w :: Val) where
  RNat :: SN n -> VRel o 'TNat ('VNat n) ('VNat n)
  RPair :: VRel o s1 a1 a2 -> VRel o s2 b1 b2 -> VRel o ('TProd s1 s2) ('VPair a1 b1) ('VPair a2 b2)
  RArr ::
    (forall v w. (Le la o -> VRel o s1 v w) -> Le lr o -> VRel o s2 (Apply f v) (Apply g w)) ->
    VRel o ('TArr s1 la s2 lr) f g

-- | Environments related at every entry whose label is visible to o.
data EnvRel (o :: Own) (g :: [(Ty, Own)]) (r1 :: [Val]) (r2 :: [Val]) where
  ENil :: EnvRel o '[] r1 r2
  ECons :: (Le l o -> VRel o s v w) -> EnvRel o g r1 r2 -> EnvRel o ('(s, l) ': g) (v ': r1) (w ': r2)

lookupRel :: VarIn g i s l -> EnvRel o g r1 r2 -> Le l o -> VRel o s (Lookup i r1) (Lookup i r2)
lookupRel VZ (ECons h _) = h
lookupRel (VS x) (ECons _ hs) = lookupRel x hs

ifzRel :: SN n -> VRel o s a1 a2 -> VRel o s b1 b2 -> VRel o s (IfzV ('VNat n) a1 b1) (IfzV ('VNat n) a2 b2)
ifzRel SZ ra _ = ra
ifzRel (SS _) _ rb = rb

-- | The fundamental lemma, by recursion on the labelling derivation.
fundamental :: Lab g t s l -> EnvRel o g r1 r2 -> Le l o -> VRel o s (Eval t r1) (Eval t r2)
fundamental (LVar _ x) hr hl = lookupRel x hr hl
fundamental (LLit n) _ _ = RNat n
fundamental (LAdd a b) hr hl = case joinElim (labelOf a) (labelOf b) hl of
  Both ha hb -> case (fundamental a hr ha, fundamental b hr hb) of
    (RNat m, RNat n) -> RNat (sPlus m n)
fundamental (LPair a b) hr hl = case joinElim (labelOf a) (labelOf b) hl of
  Both ha hb -> RPair (fundamental a hr ha) (fundamental b hr hb)
fundamental (LFst a) hr hl = case fundamental a hr hl of
  RPair r _ -> r
fundamental (LSnd a) hr hl = case fundamental a hr hl of
  RPair _ r -> r
fundamental (LIfz c a b) hr hl = case joinElim (labelOf c) (sJoin (labelOf a) (labelOf b)) hl of
  Both hc hab -> case joinElim (labelOf a) (labelOf b) hab of
    Both ha hb -> case fundamental c hr hc of
      RNat n -> ifzRel n (fundamental a hr ha) (fundamental b hr hb)
fundamental (LLam b) hr _ = RArr (\hvw hlr -> fundamental b (ECons hvw hr) hlr)
fundamental (LApp lr f x hx) hr hl = case joinElim lr (labelOf f) hl of
  Both hlr hlf -> case fundamental f hr hlf of
    RArr k -> k (\ha -> fundamental x hr (leTrans hx ha)) hlr
fundamental (LSub _ h le) hr hl = fundamental h hr (leTrans le hl)

-- ---------------------------------------------------------------------------------------------------------------
-- Ground shapes and the theorem.
-- ---------------------------------------------------------------------------------------------------------------

data Ground (s :: Ty) where
  GNat :: Ground 'TNat
  GProd :: Ground a -> Ground b -> Ground ('TProd a b)

-- | A ground value of shape s, as a singleton.
data GVal (s :: Ty) (v :: Val) where
  GVNat :: SN n -> GVal 'TNat ('VNat n)
  GVPair :: GVal a u -> GVal b w -> GVal ('TProd a b) ('VPair u w)

-- | An environment for g whose entries are ground values: a heterogeneous list of singletons.
data GEnv (g :: [(Ty, Own)]) (r :: [Val]) where
  GNil :: GEnv '[] '[]
  GCons :: GVal s v -> GEnv g r -> GEnv ('(s, l) ': g) (v ': r)

-- | Agreement on every variable whose label is at most l.
data Agree (l :: Own) (g :: [(Ty, Own)]) (r1 :: [Val]) (r2 :: [Val]) where
  ANil :: Agree l '[] r1 r2
  ACons :: (Le l' l -> v :~: w) -> Agree l g r1 r2 -> Agree l ('(s, l') ': g) (v ': r1) (w ': r2)

groundToEq :: Ground s -> VRel o s v w -> v :~: w
groundToEq GNat (RNat _) = Refl
groundToEq (GProd ga gb) (RPair ra rb) = case (groundToEq ga ra, groundToEq gb rb) of
  (Refl, Refl) -> Refl

groundOfVal :: GVal s v -> VRel o s v v
groundOfVal (GVNat n) = RNat n
groundOfVal (GVPair a b) = RPair (groundOfVal a) (groundOfVal b)

envRelOfAgree :: GEnv g r1 -> Agree l g r1 r2 -> EnvRel l g r1 r2
envRelOfAgree GNil ANil = ENil
envRelOfAgree (GCons v vs) (ACons h hs) =
  ECons (\le -> case h le of Refl -> groundOfVal v) (envRelOfAgree vs hs)

-- | own.noninterference: a term of ground shape labelled l over a context of ground entries evaluates to equal
-- results under two environments that agree on every variable whose label is at most l.
noninterference_lambda :: Lab g t s l -> Ground s -> GEnv g r1 -> Agree l g r1 r2 -> Eval t r1 :~: Eval t r2
noninterference_lambda h gs env ag =
  groundToEq gs (fundamental h (envRelOfAgree env ag) (leRefl (labelOf h)))

-- | own.noninterference at Background.
noninterference_lambda_bg :: Lab g t s 'KBg -> Ground s -> GEnv g r1 -> Agree 'KBg g r1 r2 -> Eval t r1 :~: Eval t r2
noninterference_lambda_bg = noninterference_lambda

-- | fst (3, \y. h) reads the Foreground variable h inside an unapplied closure and is labelled Background.
witness_unapplied_closure_bg ::
  SN c ->
  Lab
    '[ '( 'TNat, 'KFg c)]
    ('Fst ('Pair ('Lit ('S ('S ('S 'Z)))) ('Lam ('Var ('S 'Z)))))
    'TNat
    'KBg
witness_unapplied_closure_bg c =
  LFst (LPair (LLit (SS (SS (SS SZ)))) (closure_reading_fg c))

-- | \y. h over the context [h : nat at Fg c], with argument label Bg and latent label Fg c.
closure_reading_fg :: SN c -> Lab '[ '( 'TNat, 'KFg c)] ('Lam ('Var ('S 'Z))) ('TArr 'TNat 'KBg 'TNat ('KFg c)) 'KBg
closure_reading_fg c = LLam (LVar (SFg c) (VS VZ))

-- | The witness evaluates to 3 under any value of h, by the theorem at Background.
witness_noninterference :: SN c -> GVal 'TNat h1 -> Eval ('Fst ('Pair ('Lit ('S ('S ('S 'Z)))) ('Lam ('Var ('S 'Z))))) '[h1] :~: Eval ('Fst ('Pair ('Lit ('S ('S ('S 'Z)))) ('Lam ('Var ('S 'Z))))) '[h2]
witness_noninterference c v =
  noninterference_lambda (witness_unapplied_closure_bg c) GNat (GCons v GNil) (ACons (\le -> case le of {}) ANil)
