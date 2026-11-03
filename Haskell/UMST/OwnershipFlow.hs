-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- Twin of Lean/OwnershipFlow.lean, Coq/OwnershipFlow.v and Agda/OwnershipFlow.agda: the ownership order of design
-- instances (Bg below one atom Fg c per owner, Conflict on top), its join laws, monotonicity of a dependency closure,
-- the assignment record update, and noninterference of a first-order labelled calculus (base values, pairs,
-- projections, a zero test and a strict let; no lambda abstraction) after Abadi, Banerjee, Heintze and Riecke,
-- A core calculus of dependency, POPL 1999. Each theorem is a LiquidHaskell proof (checked when the cabal library
-- liquid-twins builds). Owners are Int; the order a <= b is the refinement ownJoin a b == b. The dependency relation
-- is a finite edge list and its closure a walk; the labelling judgment is its algorithmic form labelOf (the least
-- label of the declarative judgment with subsumption), and an environment is a list.
module UMST.OwnershipFlow where

-- | The ownership grade: Background, one Foreground atom per owner, and the top Conflict (a refusal).
data Own = Bg | Fg Int | Conflict
  deriving (Show)

{-@ reflect ownJoin @-}
ownJoin :: Own -> Own -> Own
ownJoin Bg b = b
ownJoin (Fg c) Bg = Fg c
ownJoin (Fg c) (Fg d) = if c == d then Fg c else Conflict
ownJoin (Fg _) Conflict = Conflict
ownJoin Conflict _ = Conflict

-- | Conjunction of two proof terms: both refinements enter the context.
(&&&) :: () -> () -> ()
_ &&& _ = ()

infixl 3 &&&

{-@ join_idempotent :: a:Own -> { ownJoin a a == a } @-}
join_idempotent :: Own -> ()
join_idempotent Bg = ()
join_idempotent (Fg _) = ()
join_idempotent Conflict = ()

{-@ join_commutative :: a:Own -> b:Own -> { ownJoin a b == ownJoin b a } @-}
join_commutative :: Own -> Own -> ()
join_commutative Bg Bg = ()
join_commutative Bg (Fg _) = ()
join_commutative Bg Conflict = ()
join_commutative (Fg _) Bg = ()
join_commutative (Fg _) (Fg _) = ()
join_commutative (Fg _) Conflict = ()
join_commutative Conflict Bg = ()
join_commutative Conflict (Fg _) = ()
join_commutative Conflict Conflict = ()

{-@ join_associative :: a:Own -> b:Own -> c:Own -> { ownJoin (ownJoin a b) c == ownJoin a (ownJoin b c) } @-}
join_associative :: Own -> Own -> Own -> ()
join_associative Bg _ _ = ()
join_associative Conflict _ _ = ()
join_associative (Fg _) Bg _ = ()
join_associative (Fg _) Conflict _ = ()
join_associative (Fg x) (Fg y) Bg
  | x == y = ()
  | otherwise = ()
join_associative (Fg x) (Fg y) Conflict
  | x == y = ()
  | otherwise = ()
join_associative (Fg x) (Fg y) (Fg z)
  | x == y, y == z = ()
  | x == y = ()
  | y == z = ()
  | otherwise = ()

{-@ bg_unit :: a:Own -> { ownJoin Bg a == a && ownJoin a Bg == a } @-}
bg_unit :: Own -> ()
bg_unit Bg = ()
bg_unit (Fg _) = ()
bg_unit Conflict = ()

{-@ cross_owner_join_top :: c:Int -> { d:Int | c /= d } -> { ownJoin (Fg c) (Fg d) == Conflict } @-}
cross_owner_join_top :: Int -> Int -> ()
cross_owner_join_top _ _ = ()

{-@ le_trans :: a:Own -> b:Own -> c:Own -> { _:() | ownJoin a b == b } -> { _:() | ownJoin b c == c }
      -> { ownJoin a c == c } @-}
le_trans :: Own -> Own -> Own -> () -> () -> ()
le_trans a b c _ _ = join_associative a b c

{-@ le_join_left :: a:Own -> b:Own -> { ownJoin a (ownJoin a b) == ownJoin a b } @-}
le_join_left :: Own -> Own -> ()
le_join_left a b = join_associative a a b &&& join_idempotent a

{-@ le_join_right :: a:Own -> b:Own -> { ownJoin b (ownJoin a b) == ownJoin a b } @-}
le_join_right :: Own -> Own -> ()
le_join_right a b = join_commutative a b &&& le_join_left b a &&& join_commutative b a

{-@ join_least :: a:Own -> b:Own -> c:Own -> { _:() | ownJoin a c == c } -> { _:() | ownJoin b c == c }
      -> { ownJoin (ownJoin a b) c == c } @-}
join_least :: Own -> Own -> Own -> () -> () -> ()
join_least a b c _ _ = join_associative a b c

{-@ join_monotone :: a:Own -> a':Own -> b:Own -> b':Own
      -> { _:() | ownJoin a a' == a' } -> { _:() | ownJoin b b' == b' }
      -> { ownJoin (ownJoin a b) (ownJoin a' b') == ownJoin a' b' } @-}
join_monotone :: Own -> Own -> Own -> Own -> () -> () -> ()
join_monotone a a' b b' ha hb =
  join_least a b (ownJoin a' b')
    (le_trans a a' (ownJoin a' b') ha (le_join_left a' b'))
    (le_trans b b' (ownJoin a' b') hb (le_join_right a' b'))

{-@ conflict_not_le_fg :: c:Int -> { ownJoin Conflict (Fg c) /= Fg c } @-}
conflict_not_le_fg :: Int -> ()
conflict_not_le_fg _ = ()

{-@ le_antisymm :: a:Own -> b:Own -> { _:() | ownJoin a b == b } -> { _:() | ownJoin b a == a } -> { a == b } @-}
le_antisymm :: Own -> Own -> () -> () -> ()
le_antisymm a b _ _ = join_commutative a b

{-@ order_chain :: c:Int
      -> { ownJoin Bg (Fg c) == Fg c && ownJoin (Fg c) Conflict == Conflict && ownJoin Conflict (Fg c) /= Fg c } @-}
order_chain :: Int -> ()
order_chain _ = ()

{-@ join_conflict_right :: t:Own -> { ownJoin t Conflict == Conflict } @-}
join_conflict_right :: Own -> ()
join_conflict_right Bg = ()
join_conflict_right (Fg _) = ()
join_conflict_right Conflict = ()

{-@ own_trust_algebra :: a:Own -> b:Own -> c:Own -> t:Own
      -> { ownJoin (ownJoin a b) c == ownJoin a (ownJoin b c) && ownJoin t Conflict == Conflict } @-}
own_trust_algebra :: Own -> Own -> Own -> Own -> ()
own_trust_algebra a b c t = join_associative a b c &&& join_conflict_right t

------------------------------------------------------------------------------------------------------------------------
-- Dependency closure over a finite edge list
------------------------------------------------------------------------------------------------------------------------

-- | The labelling of nodes; a node absent from it is Background.
{-@ reflect ownOf @-}
ownOf :: [(Int, Own)] -> Int -> Own
ownOf [] _ = Bg
ownOf ((n, o) : rest) x = if n == x then o else ownOf rest x

{-@ reflect hasEdge @-}
hasEdge :: [(Int, Int)] -> Int -> Int -> Bool
hasEdge [] _ _ = False
hasEdge ((p, q) : rest) x y = (p == x && q == y) || hasEdge rest x y

-- | walk es a ns b: the nodes ns lead from a to b along edges of es (the reflexive-transitive closure).
{-@ reflect walk @-}
walk :: [(Int, Int)] -> Int -> [Int] -> Int -> Bool
walk _ a [] b = a == b
walk es a (n : ns) b = hasEdge es a n && walk es n ns b

{-@ dep_monotone :: es:[(Int, Int)] -> own:[(Int, Own)]
      -> (x:Int -> y:Int -> { _:() | hasEdge es x y } -> { ownJoin (ownOf own y) (ownOf own x) == ownOf own x })
      -> a:Int -> ns:[Int] -> b:Int -> { _:() | walk es a ns b }
      -> { ownJoin (ownOf own b) (ownOf own a) == ownOf own a } / [len ns] @-}
dep_monotone :: [(Int, Int)] -> [(Int, Own)] -> (Int -> Int -> () -> ()) -> Int -> [Int] -> Int -> () -> ()
dep_monotone _ own _ a [] _ _ = join_idempotent (ownOf own a)
dep_monotone es own hE a (n : ns) b _ =
  le_trans (ownOf own b) (ownOf own n) (ownOf own a) (dep_monotone es own hE n ns b ()) (hE a n ())

{-@ dep_bg_closure :: es:[(Int, Int)] -> own:[(Int, Own)]
      -> (x:Int -> y:Int -> { _:() | hasEdge es x y } -> { ownJoin (ownOf own y) (ownOf own x) == ownOf own x })
      -> a:Int -> ns:[Int] -> b:Int -> { _:() | walk es a ns b } -> { _:() | ownOf own a == Bg }
      -> { ownOf own b == Bg } @-}
dep_bg_closure :: [(Int, Int)] -> [(Int, Own)] -> (Int -> Int -> () -> ()) -> Int -> [Int] -> Int -> () -> () -> ()
dep_bg_closure es own hE a ns b w _ = dep_monotone es own hE a ns b w &&& bg_unit (ownOf own b)

{-@ dep_no_cross_owner :: es:[(Int, Int)] -> own:[(Int, Own)]
      -> (x:Int -> y:Int -> { _:() | hasEdge es x y } -> { ownJoin (ownOf own y) (ownOf own x) == ownOf own x })
      -> a:Int -> ns:[Int] -> b:Int -> { _:() | walk es a ns b } -> c:Int -> { d:Int | d /= c }
      -> { _:() | ownOf own a == Fg c } -> { ownOf own b /= Fg d } @-}
dep_no_cross_owner
  :: [(Int, Int)] -> [(Int, Own)] -> (Int -> Int -> () -> ()) -> Int -> [Int] -> Int -> () -> Int -> Int -> () -> ()
dep_no_cross_owner es own hE a ns b w c _ _ = case ownOf own b of
  Bg -> ()
  Conflict -> ()
  Fg e -> dep_monotone es own hE a ns b w &&& fg_join e c

{-@ fg_join :: e:Int -> c:Int
      -> { (e == c => ownJoin (Fg e) (Fg c) == Fg e) && (e /= c => ownJoin (Fg e) (Fg c) == Conflict) } @-}
fg_join :: Int -> Int -> ()
fg_join _ _ = ()

-- | A witness graph: Background solver 0 and kernel 2, client instance 1 of owner 7 depending on both.
{-@ reflect witnessEdges @-}
witnessEdges :: [(Int, Int)]
witnessEdges = [(1, 0), (1, 2), (0, 2)]

{-@ reflect witnessOwn @-}
witnessOwn :: [(Int, Own)]
witnessOwn = [(1, Fg 7)]

{-@ witness_edges_monotone :: x:Int -> y:Int -> { _:() | hasEdge witnessEdges x y }
      -> { ownJoin (ownOf witnessOwn y) (ownOf witnessOwn x) == ownOf witnessOwn x } @-}
witness_edges_monotone :: Int -> Int -> () -> ()
witness_edges_monotone _ _ _ = ()

{-@ witness_solver_closure_bg :: ns:[Int] -> b:Int -> { _:() | walk witnessEdges 0 ns b }
      -> { ownOf witnessOwn b == Bg } @-}
witness_solver_closure_bg :: [Int] -> Int -> () -> ()
witness_solver_closure_bg ns b w = dep_bg_closure witnessEdges witnessOwn witness_edges_monotone 0 ns b w ()

------------------------------------------------------------------------------------------------------------------------
-- Assignment record
------------------------------------------------------------------------------------------------------------------------

-- | An assignment record: a content digest, an ownership class and a holder.
{-@ data Assignment = Assignment {content :: Int, cls :: Own, holder :: Int} @-}
data Assignment = Assignment {content :: Int, cls :: Own, holder :: Int}
  deriving (Show)

{-@ reflect assign @-}
assign :: Assignment -> Int -> Assignment
assign (Assignment c k _) h = Assignment c k h

{-@ assign_preserves_content_and_class :: r:Assignment -> h:Int
      -> { content (assign r h) == content r && cls (assign r h) == cls r && holder (assign r h) == h } @-}
assign_preserves_content_and_class :: Assignment -> Int -> ()
assign_preserves_content_and_class (Assignment _ _ _) _ = ()

------------------------------------------------------------------------------------------------------------------------
-- Labelled calculus
------------------------------------------------------------------------------------------------------------------------

data Val = VNat Int | VPair Val Val
  deriving (Show)

data Term
  = Var Int
  | Lit Int
  | Add Term Term
  | Pair Term Term
  | Fst Term
  | Snd Term
  | Ifz Term Term Term
  | Let Term Term
  deriving (Show)

{-@ measure tsize @-}
{-@ tsize :: Term -> Nat @-}
tsize :: Term -> Int
tsize (Var _) = 1
tsize (Lit _) = 1
tsize (Add a b) = 1 + tsize a + tsize b
tsize (Pair a b) = 1 + tsize a + tsize b
tsize (Fst a) = 1 + tsize a
tsize (Snd a) = 1 + tsize a
tsize (Ifz c a b) = 1 + tsize c + tsize a + tsize b
tsize (Let a b) = 1 + tsize a + tsize b

-- | Extension of an environment or a context by one binder (reflected, so specifications can name it).
{-@ reflect valCons @-}
valCons :: Val -> [Val] -> [Val]
valCons v r = v : r

{-@ reflect ownCons @-}
ownCons :: Own -> [Own] -> [Own]
ownCons l g = l : g

{-@ reflect lookupE @-}
lookupE :: [Val] -> Int -> Maybe Val
lookupE [] _ = Nothing
lookupE (v : vs) i = if i == 0 then Just v else lookupE vs (i - 1)

-- | The label of a variable; a variable outside the context is Background.
{-@ reflect ctxAt @-}
ctxAt :: [Own] -> Int -> Own
ctxAt [] _ = Bg
ctxAt (l : ls) i = if i == 0 then l else ctxAt ls (i - 1)

{-@ reflect addV @-}
addV :: Maybe Val -> Maybe Val -> Maybe Val
addV (Just (VNat m)) (Just (VNat n)) = Just (VNat (m + n))
addV _ _ = Nothing

{-@ reflect pairV @-}
pairV :: Maybe Val -> Maybe Val -> Maybe Val
pairV (Just u) (Just v) = Just (VPair u v)
pairV _ _ = Nothing

{-@ reflect fstV @-}
fstV :: Maybe Val -> Maybe Val
fstV (Just (VPair u _)) = Just u
fstV _ = Nothing

{-@ reflect sndV @-}
sndV :: Maybe Val -> Maybe Val
sndV (Just (VPair _ v)) = Just v
sndV _ = Nothing

{-@ reflect ifzV @-}
ifzV :: Maybe Val -> Maybe Val -> Maybe Val -> Maybe Val
ifzV (Just (VNat n)) a b = if n == 0 then a else b
ifzV _ _ _ = Nothing

-- | Environment-based evaluation; Nothing is the typed refusal of a stuck term.
{-@ reflect eval @-}
{-@ eval :: [Val] -> t:Term -> Maybe Val / [tsize t] @-}
eval :: [Val] -> Term -> Maybe Val
eval r (Var i) = lookupE r i
eval _ (Lit n) = Just (VNat n)
eval r (Add a b) = addV (eval r a) (eval r b)
eval r (Pair a b) = pairV (eval r a) (eval r b)
eval r (Fst a) = fstV (eval r a)
eval r (Snd a) = sndV (eval r a)
eval r (Ifz c a b) = ifzV (eval r c) (eval r a) (eval r b)
eval r (Let a b) = case eval r a of
  Nothing -> Nothing
  Just v -> eval (valCons v r) b

-- | The label of a term: the join of the labels it reads.
{-@ reflect labelOf @-}
{-@ labelOf :: [Own] -> t:Term -> Own / [tsize t] @-}
labelOf :: [Own] -> Term -> Own
labelOf g (Var i) = ctxAt g i
labelOf _ (Lit _) = Bg
labelOf g (Add a b) = ownJoin (labelOf g a) (labelOf g b)
labelOf g (Pair a b) = ownJoin (labelOf g a) (labelOf g b)
labelOf g (Fst a) = labelOf g a
labelOf g (Snd a) = labelOf g a
labelOf g (Ifz c a b) = ownJoin (labelOf g c) (ownJoin (labelOf g a) (labelOf g b))
labelOf g (Let a b) = ownJoin (labelOf g a) (labelOf (ownCons (labelOf g a) g) b)

{-@ extend_agree :: g:[Own] -> l:Own -> r1:[Val] -> r2:[Val] -> la:Own -> v:Val
      -> (i:Int -> { _:() | ownJoin (ctxAt g i) l == l } -> { lookupE r1 i == lookupE r2 i })
      -> i:Int -> { _:() | ownJoin (ctxAt (ownCons la g) i) l == l }
      -> { lookupE (valCons v r1) i == lookupE (valCons v r2) i } @-}
extend_agree :: [Own] -> Own -> [Val] -> [Val] -> Own -> Val -> (Int -> () -> ()) -> Int -> () -> ()
extend_agree _ _ _ _ _ _ agree i h = if i == 0 then () else agree (i - 1) h

{-@ noninterference :: g:[Own] -> t:Term -> l:Own -> r1:[Val] -> r2:[Val]
      -> { _:() | ownJoin (labelOf g t) l == l }
      -> (i:Int -> { _:() | ownJoin (ctxAt g i) l == l } -> { lookupE r1 i == lookupE r2 i })
      -> { eval r1 t == eval r2 t } / [tsize t] @-}
noninterference :: [Own] -> Term -> Own -> [Val] -> [Val] -> () -> (Int -> () -> ()) -> ()
noninterference _ (Var i) _ _ _ h agree = agree i h
noninterference _ (Lit _) _ _ _ _ _ = ()
noninterference g (Add a b) l r1 r2 h agree =
  noninterference g a l r1 r2 (le_trans la (ownJoin la lb) l (le_join_left la lb) h) agree
    &&& noninterference g b l r1 r2 (le_trans lb (ownJoin la lb) l (le_join_right la lb) h) agree
  where
    la = labelOf g a
    lb = labelOf g b
noninterference g (Pair a b) l r1 r2 h agree =
  noninterference g a l r1 r2 (le_trans la (ownJoin la lb) l (le_join_left la lb) h) agree
    &&& noninterference g b l r1 r2 (le_trans lb (ownJoin la lb) l (le_join_right la lb) h) agree
  where
    la = labelOf g a
    lb = labelOf g b
noninterference g (Fst a) l r1 r2 h agree = noninterference g a l r1 r2 h agree
noninterference g (Snd a) l r1 r2 h agree = noninterference g a l r1 r2 h agree
noninterference g (Ifz c a b) l r1 r2 h agree =
  noninterference g c l r1 r2 (le_trans lc (ownJoin lc lab) l (le_join_left lc lab) h) agree
    &&& noninterference g a l r1 r2 (le_trans la lab l (le_join_left la lb) hab) agree
    &&& noninterference g b l r1 r2 (le_trans lb lab l (le_join_right la lb) hab) agree
  where
    lc = labelOf g c
    la = labelOf g a
    lb = labelOf g b
    lab = ownJoin la lb
    hab = le_trans lab (ownJoin lc lab) l (le_join_right lc lab) h
noninterference g (Let a b) l r1 r2 h agree =
  case eval r2 a of
    Nothing -> iha
    Just v ->
      iha
        &&& noninterference (ownCons la g) b l (valCons v r1) (valCons v r2) hb (extend_agree g l r1 r2 la v agree)
  where
    la = labelOf g a
    lb = labelOf (ownCons la g) b
    iha = noninterference g a l r1 r2 (le_trans la (ownJoin la lb) l (le_join_left la lb) h) agree
    hb = le_trans lb (ownJoin la lb) l (le_join_right la lb) h

-- | The headline case l = Bg: a Background term depends on Background variables only.
{-@ noninterference_bg :: g:[Own] -> t:Term -> r1:[Val] -> r2:[Val] -> { _:() | labelOf g t == Bg }
      -> (i:Int -> { _:() | ctxAt g i == Bg } -> { lookupE r1 i == lookupE r2 i })
      -> { eval r1 t == eval r2 t } @-}
noninterference_bg :: [Own] -> Term -> [Val] -> [Val] -> () -> (Int -> () -> ()) -> ()
noninterference_bg g t r1 r2 _ agree = noninterference g t Bg r1 r2 (bg_unit (labelOf g t)) agreeBg
  where
    {-@ agreeBg :: i:Int -> { _:() | ownJoin (ctxAt g i) Bg == Bg } -> { lookupE r1 i == lookupE r2 i } @-}
    agreeBg :: Int -> () -> ()
    agreeBg i _ = bg_unit (ctxAt g i) &&& agree i ()

------------------------------------------------------------------------------------------------------------------------
-- Labelled lambda calculus: an executable property twin
------------------------------------------------------------------------------------------------------------------------

-- The Lean, Coq and Agda twins prove noninterference of the labelled lambda calculus by a logical relation over a
-- denotational semantics. That relation is universally quantified at function shapes, which a quantifier-free
-- refinement cannot state, and a value domain holding functions is refused by the LiquidHaskell positivity check.
-- This twin is therefore a property: a fuel-bounded closure evaluator, the algorithmic labelling, and
-- prop_noninterference_lambda, which holds when two terminating runs over environments that agree on every variable
-- whose label is at most l give equal ground results.

-- | Shapes: naturals, products, and functions with an argument label and a latent result label.
data LTy = LNat | LProd LTy LTy | LArr LTy Own LTy Own
  deriving (Show)

data LTm
  = LVar Int
  | LLit Int
  | LAdd LTm LTm
  | LPair LTm LTm
  | LFst LTm
  | LSnd LTm
  | LIfz LTm LTm LTm
  | LLam LTy Own LTy Own LTm
  | LApp LTm LTm
  deriving (Show)

data LVal = LVNat Int | LVPair LVal LVal | LVClo [LVal] LTm
  deriving (Show)

eqOwn :: Own -> Own -> Bool
eqOwn Bg Bg = True
eqOwn (Fg c) (Fg d) = c == d
eqOwn Conflict Conflict = True
eqOwn _ _ = False

leOwn :: Own -> Own -> Bool
leOwn a b = eqOwn (ownJoin a b) b

eqTy :: LTy -> LTy -> Bool
eqTy LNat LNat = True
eqTy (LProd a b) (LProd c d) = eqTy a c && eqTy b d
eqTy (LArr a la b lr) (LArr c lc d ld) = eqTy a c && eqOwn la lc && eqTy b d && eqOwn lr ld
eqTy _ _ = False

ground :: LTy -> Bool
ground LNat = True
ground (LProd a b) = ground a && ground b
ground (LArr _ _ _ _) = False

-- | The algorithmic labelling: the shape and least label of a term, or Nothing when it is not well labelled.
labelOfL :: [(LTy, Own)] -> LTm -> Maybe (LTy, Own)
labelOfL g (LVar i) = lookupCtx g i
labelOfL _ (LLit _) = Just (LNat, Bg)
labelOfL g (LAdd a b) = case (labelOfL g a, labelOfL g b) of
  (Just (LNat, la), Just (LNat, lb)) -> Just (LNat, ownJoin la lb)
  _ -> Nothing
labelOfL g (LPair a b) = case (labelOfL g a, labelOfL g b) of
  (Just (sa, la), Just (sb, lb)) -> Just (LProd sa sb, ownJoin la lb)
  _ -> Nothing
labelOfL g (LFst a) = case labelOfL g a of
  Just (LProd sa _, la) -> Just (sa, la)
  _ -> Nothing
labelOfL g (LSnd a) = case labelOfL g a of
  Just (LProd _ sb, la) -> Just (sb, la)
  _ -> Nothing
labelOfL g (LIfz c a b) = case (labelOfL g c, labelOfL g a, labelOfL g b) of
  (Just (LNat, lc), Just (sa, la), Just (sb, lb)) | eqTy sa sb -> Just (sa, ownJoin lc (ownJoin la lb))
  _ -> Nothing
labelOfL g (LLam s1 la s2 lr b) = case labelOfL ((s1, la) : g) b of
  Just (sb, lb) | eqTy sb s2 && leOwn lb lr -> Just (LArr s1 la s2 lr, Bg)
  _ -> Nothing
labelOfL g (LApp f x) = case (labelOfL g f, labelOfL g x) of
  (Just (LArr s1 la s2 lr, lf), Just (sx, lx)) | eqTy sx s1 && leOwn lx la -> Just (s2, ownJoin lr lf)
  _ -> Nothing

lookupCtx :: [(LTy, Own)] -> Int -> Maybe (LTy, Own)
lookupCtx [] _ = Nothing
lookupCtx (e : es) i = if i == 0 then Just e else lookupCtx es (i - 1)

lookupVal :: [LVal] -> Int -> Maybe LVal
lookupVal [] _ = Nothing
lookupVal (v : vs) i = if i == 0 then Just v else lookupVal vs (i - 1)

{-@ measure ltsize @-}
{-@ ltsize :: LTm -> Nat @-}
ltsize :: LTm -> Int
ltsize (LVar _) = 1
ltsize (LLit _) = 1
ltsize (LAdd a b) = 1 + ltsize a + ltsize b
ltsize (LPair a b) = 1 + ltsize a + ltsize b
ltsize (LFst a) = 1 + ltsize a
ltsize (LSnd a) = 1 + ltsize a
ltsize (LIfz c a b) = 1 + ltsize c + ltsize a + ltsize b
ltsize (LLam _ _ _ _ b) = 1 + ltsize b
ltsize (LApp f x) = 1 + ltsize f + ltsize x

-- | Call-by-value evaluation with closures; the fuel bounds the applications, and Nothing is a refusal or no fuel.
{-@ leval :: n:Nat -> [LVal] -> t:LTm -> Maybe LVal / [n, ltsize t] @-}
leval :: Int -> [LVal] -> LTm -> Maybe LVal
leval _ r (LVar i) = lookupVal r i
leval _ _ (LLit k) = Just (LVNat k)
leval n r (LAdd a b) = case (leval n r a, leval n r b) of
  (Just (LVNat x), Just (LVNat y)) -> Just (LVNat (x + y))
  _ -> Nothing
leval n r (LPair a b) = case (leval n r a, leval n r b) of
  (Just u, Just v) -> Just (LVPair u v)
  _ -> Nothing
leval n r (LFst a) = case leval n r a of
  Just (LVPair u _) -> Just u
  _ -> Nothing
leval n r (LSnd a) = case leval n r a of
  Just (LVPair _ v) -> Just v
  _ -> Nothing
leval n r (LIfz c a b) = case leval n r c of
  Just (LVNat k) -> if k == 0 then leval n r a else leval n r b
  _ -> Nothing
leval _ r (LLam _ _ _ _ b) = Just (LVClo r b)
leval n r (LApp f x) = case (leval n r f, leval n r x) of
  (Just (LVClo r' b), Just v) -> if n > 0 then leval (n - 1) (v : r') b else Nothing
  _ -> Nothing

eqGroundVal :: LVal -> LVal -> Bool
eqGroundVal (LVNat a) (LVNat b) = a == b
eqGroundVal (LVPair a b) (LVPair c d) = eqGroundVal a c && eqGroundVal b d
eqGroundVal _ _ = False

-- | The environments are well shaped for a ground context and agree on every variable whose label is at most l.
agreeL :: Own -> [(LTy, Own)] -> [LVal] -> [LVal] -> Bool
agreeL _ [] [] [] = True
agreeL l ((s, ls) : g) (v : vs) (w : ws) =
  ground s && (not (leOwn ls l) || eqGroundVal v w) && agreeL l g vs ws
agreeL _ _ _ _ = False

-- | own.noninterference, executable twin: a ground term labelled at most l gives equal results on two terminating
-- runs over environments that agree on every variable whose label is at most l.
prop_noninterference_lambda :: Int -> [(LTy, Own)] -> LTm -> Own -> [LVal] -> [LVal] -> Bool
prop_noninterference_lambda n g t l r1 r2
  | n < 0 = True
  | otherwise = case labelOfL g t of
      Just (s, lt) | ground s && leOwn lt l && agreeL l g r1 r2 -> case (leval n r1 t, leval n r2 t) of
        (Just v1, Just v2) -> eqGroundVal v1 v2
        _ -> True
      _ -> True
