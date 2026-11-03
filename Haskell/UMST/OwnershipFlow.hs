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
-- label of the declarative judgment with subsumption), and an environment is a list. Later sections: the entropy
-- arithmetic of zero information at Background and its second-law case, the lattice of grades, and the least
-- labelling of a dependency relation.
module UMST.OwnershipFlow where

-- | The ownership grade: Background, one Foreground atom per owner, and the top Conflict (a refusal).
data Own = Bg | Fg Int | Conflict
  deriving (Show, Eq)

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
  | LLet Own LTm LTm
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

labelOfL g (LLet l a b) = case labelOfL g a of
  Just (sa, la) | leOwn la l -> case labelOfL ((sa, l) : g) b of
    Just (sb, lb) -> Just (sb, ownJoin l lb)
    _ -> Nothing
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
ltsize (LLet _ a b) = 1 + ltsize a + ltsize b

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
leval n r (LLet _ a b) = case leval n r a of
  Just v -> leval n (v : r) b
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

------------------------------------------------------------------------------------------------------------------------
-- Information and the second law at Background
------------------------------------------------------------------------------------------------------------------------

-- The entropy identities of ConditionalInformation and the measureFeedback case of UMST.Process.secondLaw, restated
-- over Double for the refinement check (LiquidHaskell reads Double as a real). The output of a Background-labelled
-- term is a readout of the Background inputs by own.noninterference (UMST.OwnershipFlowTyped.noninterference_lambda),
-- which gives the data-processing orders taken here as hypotheses.

{-@ reflect miH @-}
miH :: Double -> Double -> Double -> Double
miH hX hY hXY = hX + hY - hXY

{-@ reflect cmiH @-}
cmiH :: Double -> Double -> Double -> Double -> Double
cmiH hXY1 hY hY1 hXY = hXY1 + hY - hY1 - hXY

{-@ reflect measurementEnergyH @-}
measurementEnergyH :: Double -> Double -> Double
measurementEnergyH kbt i = i * kbt

-- | The measureFeedback case of UMST.Process.secondLaw: W_ext <= -dF + k_B T I.
{-@ reflect feedbackSecondLaw @-}
feedbackSecondLaw :: Double -> Double -> Double -> Double -> Bool
feedbackSecondLaw w df kbt i = w <= (0 - df) + kbt * i

-- | own.noninterference_zero_information: a readout carries I(X; Y2 | Y1) = 0 with a zero measurement-cost bound,
-- and with independent inputs the information of the output, between 0 and the information 0 of the product joint,
-- is 0 with a zero bound.
{-@ noninterference_zero_information :: hX:Double -> hY1:Double -> hXY1:Double -> hY:Double -> hXY:Double
      -> kbt:Double -> iOut:Double -> iProd:Double
      -> { _:() | miH hX hY1 hXY1 <= miH hX hY hXY } -> { _:() | miH hX hY hXY <= miH hX hY1 hXY1 }
      -> { _:() | iOut <= iProd } -> { _:() | iProd == 0 } -> { _:() | 0 <= iOut }
      -> { cmiH hXY1 hY hY1 hXY == 0 && measurementEnergyH kbt (cmiH hXY1 hY hY1 hXY) == 0
           && iOut == 0 && measurementEnergyH kbt iOut == 0 } @-}
noninterference_zero_information ::
  Double -> Double -> Double -> Double -> Double -> Double -> Double -> Double -> () -> () -> () -> () -> () -> ()
noninterference_zero_information _ _ _ _ _ _ _ _ _ _ _ _ _ = ()

-- | own.background_feedback_extracts_no_work: at the information of a Background output about independent
-- Foreground inputs, the measureFeedback second law is W_ext <= -dF.
{-@ background_feedback_extracts_no_work :: w:Double -> df:Double -> kbt:Double -> iOut:Double -> iProd:Double
      -> { _:() | iOut <= iProd } -> { _:() | iProd == 0 } -> { _:() | 0 <= iOut }
      -> { feedbackSecondLaw w df kbt iOut <=> w <= 0 - df } @-}
background_feedback_extracts_no_work :: Double -> Double -> Double -> Double -> Double -> () -> () -> () -> ()
background_feedback_extracts_no_work _ _ _ _ _ _ _ _ = ()

------------------------------------------------------------------------------------------------------------------------
-- The product of the evidence meet order and the dual ownership order
------------------------------------------------------------------------------------------------------------------------

-- | The seven evidence forms of UMST.EvidenceFormMeet (restated: that module is not in the cabal file).
data EvForm = Derived | Bounded | Measured | Cited | Policy | Definition | Absent

{-@ reflect evRank @-}
evRank :: EvForm -> Int
evRank Absent = 0
evRank Definition = 1
evRank Policy = 2
evRank Cited = 3
evRank Measured = 4
evRank Bounded = 5
evRank Derived = 6

{-@ reflect evMeet @-}
evMeet :: EvForm -> EvForm -> EvForm
evMeet a b = if evRank a <= evRank b then a else b

{-@ reflect evJoin @-}
evJoin :: EvForm -> EvForm -> EvForm
evJoin a b = if evRank a <= evRank b then b else a

{-@ reflect evUnrank @-}
evUnrank :: Int -> EvForm
evUnrank n
  | n == 0 = Absent
  | n == 1 = Definition
  | n == 2 = Policy
  | n == 3 = Cited
  | n == 4 = Measured
  | n == 5 = Bounded
  | otherwise = Derived

-- | The rank is injective: unranking the rank gives the form back.
{-@ ev_unrank_rank :: a:EvForm -> { evUnrank (evRank a) == a } @-}
ev_unrank_rank :: EvForm -> ()
ev_unrank_rank Derived = ()
ev_unrank_rank Bounded = ()
ev_unrank_rank Measured = ()
ev_unrank_rank Cited = ()
ev_unrank_rank Policy = ()
ev_unrank_rank Definition = ()
ev_unrank_rank Absent = ()

{-@ reflect ownMeet @-}
ownMeet :: Own -> Own -> Own
ownMeet Conflict b = b
ownMeet (Fg c) Conflict = Fg c
ownMeet (Fg c) (Fg d) = if c == d then Fg c else Bg
ownMeet (Fg _) Bg = Bg
ownMeet Bg _ = Bg

{-@ own_meet_glb :: a:Own -> b:Own -> z:Own
      -> { ownJoin (ownMeet a b) a == a && ownJoin (ownMeet a b) b == b
           && ((ownJoin z a == a && ownJoin z b == b) => ownJoin z (ownMeet a b) == ownMeet a b) } @-}
own_meet_glb :: Own -> Own -> Own -> ()
own_meet_glb Bg _ _ = ()
own_meet_glb Conflict Bg _ = ()
own_meet_glb Conflict (Fg _) Bg = ()
own_meet_glb Conflict (Fg _) (Fg _) = ()
own_meet_glb Conflict (Fg _) Conflict = ()
own_meet_glb Conflict Conflict _ = ()
own_meet_glb (Fg _) Bg _ = ()
own_meet_glb (Fg _) Conflict Bg = ()
own_meet_glb (Fg _) Conflict (Fg _) = ()
own_meet_glb (Fg _) Conflict Conflict = ()
own_meet_glb (Fg c) (Fg d) z
  | c == d = case z of
      Bg -> ()
      Fg _ -> ()
      Conflict -> ()
  | otherwise = case z of
      Bg -> ()
      Fg _ -> ()
      Conflict -> ()

-- | A grade: evidence and ownership.
data Grade = Grade EvForm Own

{-@ reflect gEv @-}
gEv :: Grade -> EvForm
gEv (Grade e _) = e

{-@ reflect gOwn @-}
gOwn :: Grade -> Own
gOwn (Grade _ o) = o

-- | The product order: weaker-or-equal evidence and more-or-equally owned.
{-@ reflect gradeLe @-}
gradeLe :: Grade -> Grade -> Bool
gradeLe x y = evRank (gEv x) <= evRank (gEv y) && ownJoin (gOwn y) (gOwn x) == gOwn x

-- | The meet-based derive: the weaker evidence and the join of the owners.
{-@ reflect derive @-}
derive :: Grade -> Grade -> Grade
derive x y = Grade (evMeet (gEv x) (gEv y)) (ownJoin (gOwn x) (gOwn y))

{-@ reflect gradeJoin @-}
gradeJoin :: Grade -> Grade -> Grade
gradeJoin x y = Grade (evJoin (gEv x) (gEv y)) (ownMeet (gOwn x) (gOwn y))

{-@ ev_meet_rank :: a:EvForm -> b:EvForm
      -> { evRank (evMeet a b) <= evRank a && evRank (evMeet a b) <= evRank b
           && (evRank (evMeet a b) == evRank a || evRank (evMeet a b) == evRank b)
           && evRank a <= evRank (evJoin a b) && evRank b <= evRank (evJoin a b)
           && (evRank (evJoin a b) == evRank a || evRank (evJoin a b) == evRank b) } @-}
ev_meet_rank :: EvForm -> EvForm -> ()
ev_meet_rank a b = if evRank a <= evRank b then () else ()

-- | own.evidence_product_lattice: the product order is a partial order in which derive is the greatest lower bound and
-- gradeJoin the least upper bound, derive is monotone, and derive acts by the evidence meet on the first coordinate
-- and the ownership join on the second.
{-@ evidence_product_lattice :: x:Grade -> y:Grade -> z:Grade -> w:Grade
      -> { gradeLe x x
           && ((gradeLe x y && gradeLe y z) => gradeLe x z)
           && ((gradeLe x y && gradeLe y x) => x == y)
           && gradeLe (derive x y) x && gradeLe (derive x y) y
           && ((gradeLe z x && gradeLe z y) => gradeLe z (derive x y))
           && gradeLe x (gradeJoin x y) && gradeLe y (gradeJoin x y)
           && ((gradeLe x z && gradeLe y z) => gradeLe (gradeJoin x y) z)
           && ((gradeLe x z && gradeLe y w) => gradeLe (derive x y) (derive z w))
           && gEv (derive x y) == evMeet (gEv x) (gEv y) && gOwn (derive x y) == ownJoin (gOwn x) (gOwn y) } @-}
evidence_product_lattice :: Grade -> Grade -> Grade -> Grade -> ()
evidence_product_lattice x@(Grade ex ox) y@(Grade ey oy) z@(Grade ez oz) (Grade ew ow) =
  join_idempotent ox
    &&& gradeTrans x y z
    &&& join_commutative ox oy
    &&& ev_unrank_rank ex
    &&& ev_unrank_rank ey
    &&& ev_meet_rank ex ey
    &&& ev_meet_rank ez ew
    &&& le_join_left ox oy
    &&& le_join_right ox oy
    &&& join_associative ox oy oz
    &&& own_meet_glb ox oy oz
    &&& monotoneImpl oz ox ow oy

{-@ monotoneImpl :: a:Own -> a':Own -> b:Own -> b':Own
      -> { (ownJoin a a' == a' && ownJoin b b' == b') => ownJoin (ownJoin a b) (ownJoin a' b') == ownJoin a' b' } @-}
monotoneImpl :: Own -> Own -> Own -> Own -> ()
monotoneImpl a a' b b' =
  if ownJoin a a' == a' && ownJoin b b' == b' then join_monotone a a' b b' () () else ()

{-@ gradeTrans :: x:Grade -> y:Grade -> z:Grade -> { (gradeLe x y && gradeLe y z) => gradeLe x z } @-}
gradeTrans :: Grade -> Grade -> Grade -> ()
gradeTrans (Grade _ ox) (Grade _ oy) (Grade _ oz) = le_trans_impl oz oy ox

{-@ le_trans_impl :: a:Own -> b:Own -> c:Own
      -> { (ownJoin a b == b && ownJoin b c == c) => ownJoin a c == c } @-}
le_trans_impl :: Own -> Own -> Own -> ()
le_trans_impl a b c = join_associative a b c

------------------------------------------------------------------------------------------------------------------------
-- Least label inference
------------------------------------------------------------------------------------------------------------------------

{-@ reflect memI @-}
memI :: Int -> [Int] -> Bool
memI _ [] = False
memI x (y : ys) = x == y || memI x ys

{-@ reflect listOf @-}
listOf :: [(Int, [Int])] -> Int -> [Int]
listOf [] _ = []
listOf ((n, xs) : rest) a = if n == a then xs else listOf rest a

-- | The join of the declared labels over a list of nodes.
{-@ reflect joinOver @-}
joinOver :: [(Int, Own)] -> [Int] -> Own
joinOver _ [] = Bg
joinOver base (b : bs) = ownJoin (ownOf base b) (joinOver base bs)

-- | The least labelling: the join of the declared labels over the closure of a node.
{-@ reflect leastLabel @-}
leastLabel :: [(Int, Own)] -> [(Int, [Int])] -> Int -> Own
leastLabel base rs a = joinOver base (listOf rs a)

-- | The join of the least labels over a list of nodes.
{-@ reflect joinLeast @-}
joinLeast :: [(Int, Own)] -> [(Int, [Int])] -> [Int] -> Own
joinLeast _ _ [] = Bg
joinLeast base rs (b : bs) = ownJoin (leastLabel base rs b) (joinLeast base rs bs)

{-@ joinOver_mem :: base:[(Int, Own)] -> xs:[Int] -> b:Int -> { _:() | memI b xs }
      -> { ownJoin (ownOf base b) (joinOver base xs) == joinOver base xs } / [len xs] @-}
joinOver_mem :: [(Int, Own)] -> [Int] -> Int -> () -> ()
joinOver_mem _ [] _ _ = ()
joinOver_mem base (x : xs) b _
  | b == x = le_join_left (ownOf base x) (joinOver base xs)
  | otherwise =
      le_trans (ownOf base b) (joinOver base xs) (joinOver base (x : xs))
        (joinOver_mem base xs b ()) (le_join_right (ownOf base x) (joinOver base xs))

{-@ joinOver_least :: base:[(Int, Own)] -> xs:[Int] -> u:Own
      -> (b:Int -> { _:() | memI b xs } -> { ownJoin (ownOf base b) u == u })
      -> { ownJoin (joinOver base xs) u == u } / [len xs] @-}
joinOver_least :: [(Int, Own)] -> [Int] -> Own -> (Int -> () -> ()) -> ()
joinOver_least _ [] u _ = bg_unit u
joinOver_least base (x : xs) u h =
  join_least (ownOf base x) (joinOver base xs) u (h x ()) (joinOver_least base xs u (\b _ -> h b ()))

{-@ joinLeast_mem :: base:[(Int, Own)] -> rs:[(Int, [Int])] -> xs:[Int] -> b:Int -> { _:() | memI b xs }
      -> { ownJoin (leastLabel base rs b) (joinLeast base rs xs) == joinLeast base rs xs } / [len xs] @-}
joinLeast_mem :: [(Int, Own)] -> [(Int, [Int])] -> [Int] -> Int -> () -> ()
joinLeast_mem _ _ [] _ _ = ()
joinLeast_mem base rs (x : xs) b _
  | b == x = le_join_left (leastLabel base rs x) (joinLeast base rs xs)
  | otherwise =
      le_trans (leastLabel base rs b) (joinLeast base rs xs) (joinLeast base rs (x : xs))
        (joinLeast_mem base rs xs b ()) (le_join_right (leastLabel base rs x) (joinLeast base rs xs))

{-@ joinLeast_least :: base:[(Int, Own)] -> rs:[(Int, [Int])] -> xs:[Int] -> u:Own
      -> (b:Int -> { _:() | memI b xs } -> { ownJoin (leastLabel base rs b) u == u })
      -> { ownJoin (joinLeast base rs xs) u == u } / [len xs] @-}
joinLeast_least :: [(Int, Own)] -> [(Int, [Int])] -> [Int] -> Own -> (Int -> () -> ()) -> ()
joinLeast_least _ _ [] u _ = bg_unit u
joinLeast_least base rs (x : xs) u h =
  join_least (leastLabel base rs x) (joinLeast base rs xs) u (h x ())
    (joinLeast_least base rs xs u (\b _ -> h b ()))

-- | The closure of every node above an edge contains the closure of the node below it.
{-@ edge_closure :: es:[(Int, Int)] -> base:[(Int, Own)] -> rs:[(Int, [Int])]
      -> (a:Int -> b:Int -> ns:[Int] -> { _:() | walk es a ns b } -> { memI b (listOf rs a) })
      -> (a:Int -> b:Int -> { _:() | memI b (listOf rs a) } -> { ns:[Int] | walk es a ns b })
      -> a:Int -> b:Int -> { _:() | hasEdge es a b }
      -> { ownJoin (leastLabel base rs b) (leastLabel base rs a) == leastLabel base rs a } @-}
edge_closure ::
  [(Int, Int)] -> [(Int, Own)] -> [(Int, [Int])] -> (Int -> Int -> [Int] -> () -> ()) -> (Int -> Int -> () -> [Int]) ->
  Int -> Int -> () -> ()
edge_closure _ base rs rIn rOut a b _ =
  joinOver_least base (listOf rs b) (leastLabel base rs a)
    (\x _ -> joinOver_mem base (listOf rs a) x (rIn a x (b : rOut b x ()) ()))

-- | own.label_inference_least: over a finite edge list es, with closure lists rs (b is listed for a exactly when a walk
-- leads from a to b) and successor lists ss (b is listed for a exactly when a -> b is an edge), the labelling
-- leastLabel (the join of the declared labels base over the closure) lies above base, is monotone on every edge, lies
-- below every labelling lab that does, and is the fixed point leastLabel a = base a join (the join of leastLabel over
-- the successors of a).
{-@ label_inference_least :: es:[(Int, Int)] -> base:[(Int, Own)] -> rs:[(Int, [Int])] -> ss:[(Int, [Int])]
      -> lab:[(Int, Own)]
      -> (a:Int -> b:Int -> ns:[Int] -> { _:() | walk es a ns b } -> { memI b (listOf rs a) })
      -> (a:Int -> b:Int -> { _:() | memI b (listOf rs a) } -> { ns:[Int] | walk es a ns b })
      -> (a:Int -> b:Int -> { _:() | hasEdge es a b } -> { memI b (listOf ss a) })
      -> (a:Int -> b:Int -> { _:() | memI b (listOf ss a) } -> { hasEdge es a b })
      -> (x:Int -> { ownJoin (ownOf base x) (ownOf lab x) == ownOf lab x })
      -> (x:Int -> y:Int -> { _:() | hasEdge es x y } -> { ownJoin (ownOf lab y) (ownOf lab x) == ownOf lab x })
      -> a:Int -> b:Int
      -> { ownJoin (ownOf base a) (leastLabel base rs a) == leastLabel base rs a
           && (hasEdge es a b => ownJoin (leastLabel base rs b) (leastLabel base rs a) == leastLabel base rs a)
           && ownJoin (leastLabel base rs a) (ownOf lab a) == ownOf lab a
           && leastLabel base rs a == ownJoin (ownOf base a) (joinLeast base rs (listOf ss a)) } @-}
label_inference_least ::
  [(Int, Int)] -> [(Int, Own)] -> [(Int, [Int])] -> [(Int, [Int])] -> [(Int, Own)] ->
  (Int -> Int -> [Int] -> () -> ()) -> (Int -> Int -> () -> [Int]) ->
  (Int -> Int -> () -> ()) -> (Int -> Int -> () -> ()) ->
  (Int -> ()) -> (Int -> Int -> () -> ()) -> Int -> Int -> ()
label_inference_least es base rs ss lab rIn rOut sIn sOut hb hE a b =
  p1 &&& p2 &&& p3 &&& p4
  where
    la = leastLabel base rs a
    rhs = ownJoin (ownOf base a) (joinLeast base rs (listOf ss a))
    p1 = joinOver_mem base (listOf rs a) a (rIn a a [] ())
    p2 = if hasEdge es a b then edge_closure es base rs rIn rOut a b () else ()
    p3 = joinOver_least base (listOf rs a) (ownOf lab a)
      (\x _ -> le_trans (ownOf base x) (ownOf lab x) (ownOf lab a) (hb x)
        (dep_monotone es lab hE a (rOut a x ()) x ()))
    upper = joinOver_least base (listOf rs a) rhs (\x _ -> step_up es base rs ss rIn sIn a x (rOut a x ()))
    lower = join_least (ownOf base a) (joinLeast base rs (listOf ss a)) la p1
      (joinLeast_least base rs (listOf ss a) la (\n _ -> edge_closure es base rs rIn rOut a n (sOut a n ())))
    p4 = upper &&& lower &&& le_antisymm la rhs upper lower

{-@ step_up :: es:[(Int, Int)] -> base:[(Int, Own)] -> rs:[(Int, [Int])] -> ss:[(Int, [Int])]
      -> (a:Int -> b:Int -> ns:[Int] -> { _:() | walk es a ns b } -> { memI b (listOf rs a) })
      -> (a:Int -> b:Int -> { _:() | hasEdge es a b } -> { memI b (listOf ss a) })
      -> a:Int -> x:Int -> { ns:[Int] | walk es a ns x }
      -> { ownJoin (ownOf base x) (ownJoin (ownOf base a) (joinLeast base rs (listOf ss a)))
             == ownJoin (ownOf base a) (joinLeast base rs (listOf ss a)) } @-}
step_up ::
  [(Int, Int)] -> [(Int, Own)] -> [(Int, [Int])] -> [(Int, [Int])] ->
  (Int -> Int -> [Int] -> () -> ()) -> (Int -> Int -> () -> ()) -> Int -> Int -> [Int] -> ()
step_up _ base rs ss _ _ a _ [] = le_join_left (ownOf base a) (joinLeast base rs (listOf ss a))
step_up _ base rs ss rIn sIn a x (n : ns) =
  le_trans (ownOf base x) (leastLabel base rs n) rhs
    (joinOver_mem base (listOf rs n) x (rIn n x ns ()))
    (le_trans (leastLabel base rs n) (joinLeast base rs (listOf ss a)) rhs
      (joinLeast_mem base rs (listOf ss a) n (sIn a n ()))
      (le_join_right (ownOf base a) (joinLeast base rs (listOf ss a))))
  where
    rhs = ownJoin (ownOf base a) (joinLeast base rs (listOf ss a))
