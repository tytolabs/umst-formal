-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE PolyKinds #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeOperators #-}
-- |
-- Type-level twin of the labelled lambda calculus of Lean/OwnershipFlow.lean, Coq/OwnershipFlow.v and the module
-- Lambda of Agda/OwnershipFlow.agda, after Abadi, Banerjee, Heintze and Riecke, A core calculus of dependency,
-- POPL 1999: naturals, add, pairs, projections, a zero test, a strict let, abstraction with an argument label and
-- a latent label, and application, with subsumption. GHC checks the proofs: each theorem is a function whose result
-- type is a propositional equality (:~:).
--
-- Encoding. Owners are promoted Peano naturals with a decidable equality given by the GADT NeqN; the lattice Own is
-- promoted (KBg below one atom KFg c per owner below KConflict) and its join is the relation JoinR, the graph of
-- the join function (joinTotal and joinFunctional). Terms are promoted de Bruijn terms; a labelling derivation
-- Lab g t s l is a GADT indexed by the context g of (shape, label) entries, the term t, its shape s and its label l,
-- with the rules of the Agda relation Lab. Evaluation is the call-by-value big-step relation Ev over environments
-- that are type-level lists of naturals, pairs and closures. No type family occurs and UndecidableInstances is off,
-- so no type-level reduction is assumed to terminate.
--
-- Totality. evaluate proves that every labelled term evaluates in every environment of reducible values (a unary
-- logical relation Red in the style of Tait), and evDet that the evaluation is deterministic, so Ev is the graph of
-- a total function, the denotation leval of the Agda module Lambda. GHC checks types and the exhaustiveness of every
-- match; it does not check the termination of value-level recursion, and the proof functions (fundamental, evaluate,
-- evDet, lookupRel, lookupRed, plusFun, plusTotal, neqIrrefl, decN) recur structurally on their first GADT argument,
-- the same definitions Agda checks under --safe (fundamental, leval).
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

-- | Two different naturals.
data NeqN (a :: N) (b :: N) where
  NZS :: NeqN 'Z ('S b)
  NSZ :: NeqN ('S a) 'Z
  NSS :: NeqN a b -> NeqN ('S a) ('S b)

-- | No natural differs from itself.
neqIrrefl :: NeqN a a -> b
neqIrrefl (NSS n) = neqIrrefl n

-- | The decision of owner equality.
data DecN (a :: N) (b :: N) where
  Same :: DecN a a
  Differ :: NeqN a b -> DecN a b

decN :: SN a -> SN b -> DecN a b
decN SZ SZ = Same
decN SZ (SS _) = Differ NZS
decN (SS _) SZ = Differ NSZ
decN (SS a) (SS b) = case decN a b of
  Same -> Same
  Differ n -> Differ (NSS n)

-- | The ownership grade: Background, one Foreground atom per owner, and the top Conflict.
data Own = KBg | KFg N | KConflict

data SOwn (o :: Own) where
  SBg :: SOwn 'KBg
  SFg :: SN c -> SOwn ('KFg c)
  SConflict :: SOwn 'KConflict

-- | The join as a relation: JoinR a b c when a joined with b is c.
data JoinR (a :: Own) (b :: Own) (c :: Own) where
  JBgL :: JoinR 'KBg b b
  JFgBg :: JoinR ('KFg c) 'KBg ('KFg c)
  JFgSame :: JoinR ('KFg c) ('KFg c) ('KFg c)
  JFgDiff :: NeqN c d -> JoinR ('KFg c) ('KFg d) 'KConflict
  JFgTop :: JoinR ('KFg c) 'KConflict 'KConflict
  JTop :: JoinR 'KConflict b 'KConflict

-- | A join exists with its singleton.
data SomeJoin (a :: Own) (b :: Own) where
  SomeJoin :: SOwn c -> JoinR a b c -> SomeJoin a b

joinTotal :: SOwn a -> SOwn b -> SomeJoin a b
joinTotal SBg b = SomeJoin b JBgL
joinTotal (SFg c) SBg = SomeJoin (SFg c) JFgBg
joinTotal (SFg c) (SFg d) = case decN c d of
  Same -> SomeJoin (SFg c) JFgSame
  Differ n -> SomeJoin SConflict (JFgDiff n)
joinTotal (SFg _) SConflict = SomeJoin SConflict JFgTop
joinTotal SConflict _ = SomeJoin SConflict JTop

-- | The join relation is functional, so JoinR is the graph of the join of the Lean, Coq and Agda twins.
joinFunctional :: JoinR a b c -> JoinR a b c' -> c :~: c'
joinFunctional JBgL JBgL = Refl
joinFunctional JFgBg JFgBg = Refl
joinFunctional JFgSame JFgSame = Refl
joinFunctional JFgSame (JFgDiff n) = neqIrrefl n
joinFunctional (JFgDiff n) JFgSame = neqIrrefl n
joinFunctional (JFgDiff _) (JFgDiff _) = Refl
joinFunctional JFgTop JFgTop = Refl
joinFunctional JTop JTop = Refl

-- | own.join_idempotent at the type level.
join_idempotent_ty :: JoinR a a c -> c :~: a
join_idempotent_ty JBgL = Refl
join_idempotent_ty JFgSame = Refl
join_idempotent_ty (JFgDiff n) = neqIrrefl n
join_idempotent_ty JTop = Refl

joinOwn :: SOwn a -> SOwn b -> JoinR a b c -> SOwn c
joinOwn _ b JBgL = b
joinOwn a _ JFgBg = a
joinOwn a _ JFgSame = a
joinOwn _ _ (JFgDiff _) = SConflict
joinOwn _ _ JFgTop = SConflict
joinOwn _ _ JTop = SConflict

-- | Background is a right unit of the join.
joinBgRight :: SOwn a -> JoinR a 'KBg a
joinBgRight SBg = JBgL
joinBgRight (SFg _) = JFgBg
joinBgRight SConflict = JTop

-- | The ownership order: Bg is least, each atom is below itself, Conflict is greatest.
data Le (a :: Own) (b :: Own) where
  LeBg :: Le 'KBg b
  LeFg :: Le ('KFg c) ('KFg c)
  LeTop :: Le a 'KConflict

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

joinElim :: JoinR a b c -> Le c o -> Both (Le a o) (Le b o)
joinElim JBgL h = Both LeBg h
joinElim JFgBg h = Both h LeBg
joinElim JFgSame h = Both h h
joinElim (JFgDiff _) LeTop = Both LeTop LeTop
joinElim JFgTop LeTop = Both LeTop LeTop
joinElim JTop LeTop = Both LeTop LeTop

-- ---------------------------------------------------------------------------------------------------------------
-- The calculus.
-- ---------------------------------------------------------------------------------------------------------------

-- | Shapes: naturals, products, and functions carrying the argument label and the latent result label.
data Ty = TNat | TProd Ty Ty | TArr Ty Own Ty Own

-- | Terms in de Bruijn form; Let binds index 0 in its body.
data Tm = Var N | Lit N | Add Tm Tm | Pair Tm Tm | Fst Tm | Snd Tm | Ifz Tm Tm Tm | Lam Tm | App Tm Tm | Let Tm Tm

-- | Values: naturals, pairs and closures over an environment.
data Val = VNat N | VPair Val Val | VClo Tm [Val]

data PlusR (m :: N) (n :: N) (k :: N) where
  PZ :: PlusR 'Z n n
  PS :: PlusR m n k -> PlusR ('S m) n ('S k)

data SomePlus (m :: N) (n :: N) where
  SomePlus :: SN k -> PlusR m n k -> SomePlus m n

plusTotal :: SN m -> SN n -> SomePlus m n
plusTotal SZ n = SomePlus n PZ
plusTotal (SS m) n = case plusTotal m n of SomePlus k p -> SomePlus (SS k) (PS p)

plusFun :: PlusR m n k -> PlusR m n k' -> k :~: k'
plusFun PZ PZ = Refl
plusFun (PS p) (PS q) = case plusFun p q of Refl -> Refl

data LookupR (i :: N) (r :: [Val]) (v :: Val) where
  LZ :: LookupR 'Z (v ': r) v
  LS :: LookupR i r v -> LookupR ('S i) (w ': r) v

-- | Call-by-value big-step evaluation; an abstraction evaluates to its closure and a strict let evaluates its bound
-- term first.
data Ev (r :: [Val]) (t :: Tm) (v :: Val) where
  EVar :: LookupR i r v -> Ev r ('Var i) v
  ELit :: Ev r ('Lit n) ('VNat n)
  EAdd :: Ev r a ('VNat m) -> Ev r b ('VNat n) -> PlusR m n k -> Ev r ('Add a b) ('VNat k)
  EPair :: Ev r a u -> Ev r b w -> Ev r ('Pair a b) ('VPair u w)
  EFst :: Ev r a ('VPair u w) -> Ev r ('Fst a) u
  ESnd :: Ev r a ('VPair u w) -> Ev r ('Snd a) w
  EIfzZ :: Ev r c ('VNat 'Z) -> Ev r a v -> Ev r ('Ifz c a b) v
  EIfzS :: Ev r c ('VNat ('S n)) -> Ev r b v -> Ev r ('Ifz c a b) v
  ELam :: Ev r ('Lam b) ('VClo b r)
  EApp :: Ev r f ('VClo b e) -> Ev r x v -> Ev (v ': e) b w -> Ev r ('App f x) w
  ELet :: Ev r a v -> Ev (v ': r) b w -> Ev r ('Let a b) w

-- | Evaluation is deterministic.
evDet :: Ev r t v -> Ev r t w -> v :~: w
evDet (EVar l1) (EVar l2) = lookupDet l1 l2
evDet ELit ELit = Refl
evDet (EAdd a1 b1 p1) (EAdd a2 b2 p2) = case (evDet a1 a2, evDet b1 b2) of
  (Refl, Refl) -> plusFunNat p1 p2
evDet (EPair a1 b1) (EPair a2 b2) = case (evDet a1 a2, evDet b1 b2) of (Refl, Refl) -> Refl
evDet (EFst a1) (EFst a2) = case evDet a1 a2 of Refl -> Refl
evDet (ESnd a1) (ESnd a2) = case evDet a1 a2 of Refl -> Refl
evDet (EIfzZ _ a1) (EIfzZ _ a2) = evDet a1 a2
evDet (EIfzS _ b1) (EIfzS _ b2) = evDet b1 b2
evDet (EIfzZ c1 _) (EIfzS c2 _) = case evDet c1 c2 of {}
evDet (EIfzS c1 _) (EIfzZ c2 _) = case evDet c1 c2 of {}
evDet ELam ELam = Refl
evDet (EApp f1 x1 b1) (EApp f2 x2 b2) = case (evDet f1 f2, evDet x1 x2) of (Refl, Refl) -> evDet b1 b2
evDet (ELet a1 b1) (ELet a2 b2) = case evDet a1 a2 of Refl -> evDet b1 b2

lookupDet :: LookupR i r v -> LookupR i r w -> v :~: w
lookupDet LZ LZ = Refl
lookupDet (LS a) (LS b) = lookupDet a b

plusFunNat :: PlusR m n k -> PlusR m n k' -> 'VNat k :~: 'VNat k'
plusFunNat p q = case plusFun p q of Refl -> Refl

-- | A variable of the context at index i, with its shape and label.
data VarIn (g :: [(Ty, Own)]) (i :: N) (s :: Ty) (l :: Own) where
  VZ :: VarIn ('(s, l) ': g) 'Z s l
  VS :: VarIn g i s l -> VarIn (e ': g) ('S i) s l

-- | The labelling derivation: t has shape s and label l over the context g. The join of two labels is carried by a
-- JoinR witness.
data Lab (g :: [(Ty, Own)]) (t :: Tm) (s :: Ty) (l :: Own) where
  LVar :: SOwn l -> VarIn g i s l -> Lab g ('Var i) s l
  LLit :: SN n -> Lab g ('Lit n) 'TNat 'KBg
  LAdd :: Lab g a 'TNat l1 -> Lab g b 'TNat l2 -> JoinR l1 l2 l -> Lab g ('Add a b) 'TNat l
  LPair :: Lab g a s1 l1 -> Lab g b s2 l2 -> JoinR l1 l2 l -> Lab g ('Pair a b) ('TProd s1 s2) l
  LFst :: Lab g a ('TProd s1 s2) l -> Lab g ('Fst a) s1 l
  LSnd :: Lab g a ('TProd s1 s2) l -> Lab g ('Snd a) s2 l
  LIfz :: Lab g c 'TNat l0 -> Lab g a s l1 -> Lab g b s l2 -> JoinR l1 l2 l12 -> JoinR l0 l12 l -> Lab g ('Ifz c a b) s l
  LLam :: Lab ('(s1, la) ': g) b s2 lr -> Lab g ('Lam b) ('TArr s1 la s2 lr) 'KBg
  LApp ::
    SOwn lr ->
    Lab g f ('TArr s1 la s2 lr) lf ->
    Lab g x s1 lx ->
    Le lx la ->
    JoinR lr lf l ->
    Lab g ('App f x) s2 l
  LLet :: Lab g a s1 la -> Lab ('(s1, la) ': g) b s2 l2 -> JoinR la l2 l -> Lab g ('Let a b) s2 l
  LSub :: SOwn l' -> Lab g t s l -> Le l l' -> Lab g t s l'

labelOf :: Lab g t s l -> SOwn l
labelOf (LVar l _) = l
labelOf (LLit _) = SBg
labelOf (LAdd a b j) = joinOwn (labelOf a) (labelOf b) j
labelOf (LPair a b j) = joinOwn (labelOf a) (labelOf b) j
labelOf (LFst a) = labelOf a
labelOf (LSnd a) = labelOf a
labelOf (LIfz c a b j12 j) = joinOwn (labelOf c) (joinOwn (labelOf a) (labelOf b) j12) j
labelOf (LLam _) = SBg
labelOf (LApp lr f _ _ j) = joinOwn lr (labelOf f) j
labelOf (LLet a b j) = joinOwn (labelOf a) (labelOf b) j
labelOf (LSub l _ _) = l

-- ---------------------------------------------------------------------------------------------------------------
-- Totality: every labelled term evaluates.
-- ---------------------------------------------------------------------------------------------------------------

-- | Reducible values of a shape: naturals, pairs of reducible values, and closures that send every reducible
-- argument to an evaluation with a reducible result.
data Red (s :: Ty) (v :: Val) where
  RdNat :: SN n -> Red 'TNat ('VNat n)
  RdPair :: Red a u -> Red b w -> Red ('TProd a b) ('VPair u w)
  RdArr :: (forall v. Red s1 v -> Res (v ': e) b s2) -> Red ('TArr s1 la s2 lr) ('VClo b e)

-- | An evaluation of t in r with a reducible result of shape s.
data Res (r :: [Val]) (t :: Tm) (s :: Ty) where
  Res :: Ev r t v -> Red s v -> Res r t s

-- | An environment of reducible values for g.
data REnv (g :: [(Ty, Own)]) (r :: [Val]) where
  RNil :: REnv '[] '[]
  RCons :: Red s v -> REnv g r -> REnv ('(s, l) ': g) (v ': r)

lookupRed :: VarIn g i s l -> REnv g r -> Res r ('Var i) s
lookupRed VZ (RCons v _) = Res (EVar LZ) v
lookupRed (VS x) (RCons _ vs) = case lookupRed x vs of Res (EVar p) v -> Res (EVar (LS p)) v

-- | Every labelled term evaluates, in every environment of reducible values, to a reducible value.
evaluate :: Lab g t s l -> REnv g r -> Res r t s
evaluate (LVar _ x) env = lookupRed x env
evaluate (LLit n) _ = Res ELit (RdNat n)
evaluate (LAdd a b _) env = case (evaluate a env, evaluate b env) of
  (Res ea (RdNat m), Res eb (RdNat n)) -> case plusTotal m n of
    SomePlus k p -> Res (EAdd ea eb p) (RdNat k)
evaluate (LPair a b _) env = case (evaluate a env, evaluate b env) of
  (Res ea ra, Res eb rb) -> Res (EPair ea eb) (RdPair ra rb)
evaluate (LFst a) env = case evaluate a env of Res e (RdPair ra _) -> Res (EFst e) ra
evaluate (LSnd a) env = case evaluate a env of Res e (RdPair _ rb) -> Res (ESnd e) rb
evaluate (LIfz c a b _ _) env = case evaluate c env of
  Res ec (RdNat SZ) -> case evaluate a env of Res ea ra -> Res (EIfzZ ec ea) ra
  Res ec (RdNat (SS _)) -> case evaluate b env of Res eb rb -> Res (EIfzS ec eb) rb
evaluate (LLam b) env = Res ELam (RdArr (\v -> evaluate b (RCons v env)))
evaluate (LApp _ f x _ _) env = case evaluate f env of
  Res ef (RdArr k) -> case evaluate x env of
    Res ex rx -> case k rx of Res eb rb -> Res (EApp ef ex eb) rb
evaluate (LLet a b _) env = case evaluate a env of
  Res ea ra -> case evaluate b (RCons ra env) of Res eb rb -> Res (ELet ea eb) rb
evaluate (LSub _ h _) env = evaluate h env

-- ---------------------------------------------------------------------------------------------------------------
-- The logical relation and the fundamental lemma.
-- ---------------------------------------------------------------------------------------------------------------

-- | Values related at observer o and shape s: equal naturals, componentwise pairs, and closures whose evaluations on
-- related arguments (when the argument label is visible) are related (when the latent label is visible).
data VRel (o :: Own) (s :: Ty) (v :: Val) (w :: Val) where
  RNat :: VRel o 'TNat ('VNat n) ('VNat n)
  RPair :: VRel o s1 a1 a2 -> VRel o s2 b1 b2 -> VRel o ('TProd s1 s2) ('VPair a1 b1) ('VPair a2 b2)
  RArr ::
    (forall v w v' w'. (Le la o -> VRel o s1 v w) -> Le lr o -> Ev (v ': e1) b1 v' -> Ev (w ': e2) b2 w' -> VRel o s2 v' w') ->
    VRel o ('TArr s1 la s2 lr) ('VClo b1 e1) ('VClo b2 e2)

-- | Environments related at every entry whose label is visible to o.
data EnvRel (o :: Own) (g :: [(Ty, Own)]) (r1 :: [Val]) (r2 :: [Val]) where
  ENil :: EnvRel o '[] r1 r2
  ECons :: (Le l o -> VRel o s v w) -> EnvRel o g r1 r2 -> EnvRel o ('(s, l) ': g) (v ': r1) (w ': r2)

lookupRel :: VarIn g i s l -> EnvRel o g r1 r2 -> Le l o -> LookupR i r1 v1 -> LookupR i r2 v2 -> VRel o s v1 v2
lookupRel VZ (ECons h _) hl LZ LZ = h hl
lookupRel (VS x) (ECons _ hs) hl (LS p) (LS q) = lookupRel x hs hl p q

-- | The fundamental lemma, by recursion on the labelling derivation.
fundamental :: Lab g t s l -> EnvRel o g r1 r2 -> Le l o -> Ev r1 t v1 -> Ev r2 t v2 -> VRel o s v1 v2
fundamental (LVar _ x) hr hl (EVar p) (EVar q) = lookupRel x hr hl p q
fundamental (LLit _) _ _ ELit ELit = RNat
fundamental (LAdd a b j) hr hl (EAdd a1 b1 p1) (EAdd a2 b2 p2) = case joinElim j hl of
  Both ha hb -> case (fundamental a hr ha a1 a2, fundamental b hr hb b1 b2) of
    (RNat, RNat) -> case plusFun p1 p2 of Refl -> RNat
fundamental (LPair a b j) hr hl (EPair a1 b1) (EPair a2 b2) = case joinElim j hl of
  Both ha hb -> RPair (fundamental a hr ha a1 a2) (fundamental b hr hb b1 b2)
fundamental (LFst a) hr hl (EFst e1) (EFst e2) = case fundamental a hr hl e1 e2 of RPair r _ -> r
fundamental (LSnd a) hr hl (ESnd e1) (ESnd e2) = case fundamental a hr hl e1 e2 of RPair _ r -> r
fundamental (LIfz c a b j12 j) hr hl ev1 ev2 = case joinElim j hl of
  Both hc hab -> case joinElim j12 hab of
    Both ha hb -> case (ev1, ev2) of
      (EIfzZ _ a1, EIfzZ _ a2) -> fundamental a hr ha a1 a2
      (EIfzS _ b1, EIfzS _ b2) -> fundamental b hr hb b1 b2
      (EIfzZ c1 _, EIfzS c2 _) -> case fundamental c hr hc c1 c2 of {}
      (EIfzS c1 _, EIfzZ c2 _) -> case fundamental c hr hc c1 c2 of {}
fundamental (LLam b) hr _ ELam ELam = RArr (\hvw hlr e1 e2 -> fundamental b (ECons hvw hr) hlr e1 e2)
fundamental (LApp _ f x hx j) hr hl (EApp f1 x1 b1) (EApp f2 x2 b2) = case joinElim j hl of
  Both hlr hlf -> case fundamental f hr hlf f1 f2 of
    RArr k -> k (\ha -> fundamental x hr (leTrans hx ha) x1 x2) hlr b1 b2
fundamental (LLet a b j) hr hl (ELet a1 b1) (ELet a2 b2) = case joinElim j hl of
  Both _ hb -> fundamental b (ECons (\h -> fundamental a hr h a1 a2) hr) hb b1 b2
fundamental (LSub _ h le) hr hl e1 e2 = fundamental h hr (leTrans le hl) e1 e2

-- ---------------------------------------------------------------------------------------------------------------
-- Ground shapes and the theorems.
-- ---------------------------------------------------------------------------------------------------------------

data Ground (s :: Ty) where
  GNat :: Ground 'TNat
  GProd :: Ground a -> Ground b -> Ground ('TProd a b)

-- | A ground value of shape s.
data GVal (s :: Ty) (v :: Val) where
  GVNat :: GVal 'TNat ('VNat n)
  GVPair :: GVal a u -> GVal b w -> GVal ('TProd a b) ('VPair u w)

-- | An environment for g whose entries are ground values.
data GEnv (g :: [(Ty, Own)]) (r :: [Val]) where
  GNil :: GEnv '[] '[]
  GCons :: GVal s v -> GEnv g r -> GEnv ('(s, l) ': g) (v ': r)

-- | Agreement on every variable whose label is at most l.
data Agree (l :: Own) (g :: [(Ty, Own)]) (r1 :: [Val]) (r2 :: [Val]) where
  ANil :: Agree l '[] r1 r2
  ACons :: (Le l' l -> v :~: w) -> Agree l g r1 r2 -> Agree l ('(s, l') ': g) (v ': r1) (w ': r2)

groundToEq :: Ground s -> VRel o s v w -> v :~: w
groundToEq GNat RNat = Refl
groundToEq (GProd ga gb) (RPair ra rb) = case (groundToEq ga ra, groundToEq gb rb) of
  (Refl, Refl) -> Refl

groundOfVal :: GVal s v -> VRel o s v v
groundOfVal GVNat = RNat
groundOfVal (GVPair a b) = RPair (groundOfVal a) (groundOfVal b)

envRelOfAgree :: GEnv g r1 -> Agree l g r1 r2 -> EnvRel l g r1 r2
envRelOfAgree GNil ANil = ENil
envRelOfAgree (GCons v vs) (ACons h hs) =
  ECons (\le -> case h le of Refl -> groundOfVal v) (envRelOfAgree vs hs)

-- | own.noninterference: in the labelled lambda calculus, a term of ground shape labelled l over a context of ground
-- entries evaluates to equal results under two environments that agree on every variable whose label is at most l.
noninterference_lambda ::
  Lab g t s l -> Ground s -> GEnv g r1 -> Agree l g r1 r2 -> Ev r1 t v1 -> Ev r2 t v2 -> v1 :~: v2
noninterference_lambda h gs env ag e1 e2 =
  groundToEq gs (fundamental h (envRelOfAgree env ag) (leRefl (labelOf h)) e1 e2)

-- | own.noninterference at Background.
noninterference_lambda_bg ::
  Lab g t s 'KBg -> Ground s -> GEnv g r1 -> Agree 'KBg g r1 r2 -> Ev r1 t v1 -> Ev r2 t v2 -> v1 :~: v2
noninterference_lambda_bg = noninterference_lambda

-- | own.curry_to_background: if the context extended by p at Fg c labels t at l, the context labels the abstraction
-- over p at Bg with argument label Fg c and latent label l; its application to a term p labelled at most Fg c is
-- labelled l, and evaluates to what t evaluates to at the value of p: the factorisation x = x'(p).
curry_to_background ::
  SOwn l ->
  Lab ('(s1, 'KFg c) ': g) t s2 l ->
  Lab g p s1 lp ->
  Le lp ('KFg c) ->
  Ev r p v ->
  Ev (v ': r) t w ->
  Ev r ('App ('Lam t) p) w' ->
  Both (Lab g ('Lam t) ('TArr s1 ('KFg c) s2 l) 'KBg) (Both (Lab g ('App ('Lam t) p) s2 l) (w :~: w'))
curry_to_background l h hp hlp ep et ea =
  Both (LLam h) (Both (LApp l (LLam h) hp hlp (joinBgRight l)) factor)
  where
    factor = case ea of EApp ELam ep' eb -> case evDet ep ep' of Refl -> evDet et eb

-- | fst (3, \y. h) reads the Foreground variable h inside an unapplied closure and is labelled Background.
witness_unapplied_closure_bg ::
  SN c ->
  Lab
    '[ '( 'TNat, 'KFg c)]
    ('Fst ('Pair ('Lit ('S ('S ('S 'Z)))) ('Lam ('Var ('S 'Z)))))
    'TNat
    'KBg
witness_unapplied_closure_bg c =
  LFst (LPair (LLit (SS (SS (SS SZ)))) (closure_reading_fg c) JBgL)

-- | \y. h over the context [h : nat at Fg c], with argument label Bg and latent label Fg c.
closure_reading_fg :: SN c -> Lab '[ '( 'TNat, 'KFg c)] ('Lam ('Var ('S 'Z))) ('TArr 'TNat 'KBg 'TNat ('KFg c)) 'KBg
closure_reading_fg c = LLam (LVar (SFg c) (VS VZ))

-- | The witness evaluates to the same value under any two values of h, by the theorem at Background.
witness_noninterference ::
  SN c ->
  Ev '[ 'VNat h1] ('Fst ('Pair ('Lit ('S ('S ('S 'Z)))) ('Lam ('Var ('S 'Z))))) v1 ->
  Ev '[ 'VNat h2] ('Fst ('Pair ('Lit ('S ('S ('S 'Z)))) ('Lam ('Var ('S 'Z))))) v2 ->
  v1 :~: v2
witness_noninterference c =
  noninterference_lambda (witness_unapplied_closure_bg c) GNat (GCons GVNat GNil) (ACons (\le -> case le of {}) ANil)

-- | The witness evaluates, by evaluate.
witness_evaluates :: SN c -> SN h -> Res '[ 'VNat h] ('Fst ('Pair ('Lit ('S ('S ('S 'Z)))) ('Lam ('Var ('S 'Z))))) 'TNat
witness_evaluates c h = evaluate (witness_unapplied_closure_bg c) (RCons (RdNat h) RNil)
