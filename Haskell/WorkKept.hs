-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
-- |
-- Twin of Lean/WorkKept.lean, Coq/WorkKept.v and Agda/WorkKept.agda: the laws the family sort of failed attempts
-- relies on. Each law is a LiquidHaskell proof (checked when the cabal library liquid-twins builds). An attempt
-- carries the obligations it covers, its evidence grade (the meet order of UMST.EvidenceFormMeet) and the landed work
-- it kept; obligations are a Data.Set value and landed work a list of rows whose element set (elts) is the SMT set
-- theory, so subset and union are decided by the solver. (1) Dominance
-- is a partial order. (2) The family join is the least upper bound in dominance and is monotone, and the elements of
-- two ledgers laid end to end are the union of their elements. (3) Every route and every composite of routes keeps
-- the work it starts with. (4) A step's account has dF + D = W_in with D >= 0, accounts add under composition and
-- the work kept stays above the start. (5) A curl-free comparison flow is skew and the gradient of its potential,
-- which orders attempts consistently with dominance. The work kept is counted by card, the number of distinct rows of
-- a list, which is the Lean Finset card of the same rows: a route step satisfies the one inequality with slack the
-- work redone, and the flow of work kept is curl-free and non-negative along dominance.
module WorkKept where

import qualified Data.Set as S
import UMST.EvidenceFormMeet (EvidenceForm (..), meet, meet_associative, meet_commutative, meet_idempotent, rank)
import UMST.OwnershipFlow (evJoin)
import UMST.CoreAdmissibleQ (QNum, ratQ, ratQ_zero)

-- | A ledger row: its id and the ids of the rows it references.
type Row = (Int, [Int])

-- | Conjunction of two proof terms: both refinements enter the context.
(&&&) :: () -> () -> ()
_ &&& _ = ()

infixl 3 &&&

-- * The grade order of the evidence meet

{-@ reflect gradeLe @-}
gradeLe :: EvidenceForm -> EvidenceForm -> Bool
gradeLe b a = meet b a == b

{-@ gradeLe_refl :: a:EvidenceForm -> { gradeLe a a } @-}
gradeLe_refl :: EvidenceForm -> ()
gradeLe_refl a = meet_idempotent a

{-@ gradeLe_trans :: a:EvidenceForm -> b:EvidenceForm -> c:EvidenceForm
      -> { gradeLe a b && gradeLe b c => gradeLe a c } @-}
gradeLe_trans :: EvidenceForm -> EvidenceForm -> EvidenceForm -> ()
gradeLe_trans a b c = meet_associative a b c

{-@ gradeLe_antisym :: a:EvidenceForm -> b:EvidenceForm -> { gradeLe a b && gradeLe b a => a == b } @-}
gradeLe_antisym :: EvidenceForm -> EvidenceForm -> ()
gradeLe_antisym a b = meet_commutative a b

-- The join of two grades is evJoin of UMST.OwnershipFlow, the stronger of the two forms.

{-@ evJoin_ub :: a:EvidenceForm -> b:EvidenceForm -> { gradeLe a (evJoin a b) && gradeLe b (evJoin a b) } @-}
evJoin_ub :: EvidenceForm -> EvidenceForm -> ()
evJoin_ub a b
  | rank a <= rank b = ()
  | otherwise = ()

{-@ evJoin_lub :: a:EvidenceForm -> b:EvidenceForm -> c:EvidenceForm
      -> { gradeLe a c && gradeLe b c => gradeLe (evJoin a b) c } @-}
evJoin_lub :: EvidenceForm -> EvidenceForm -> EvidenceForm -> ()
evJoin_lub a b _
  | rank a <= rank b = ()
  | otherwise = ()

-- * The rows of a list

-- | Whether a row is in a list.
{-@ reflect memb @-}
{-@ memb :: Row -> s:[Row] -> Bool / [len s] @-}
memb :: Row -> [Row] -> Bool
memb _ [] = False
memb x (y : ys) = x == y || memb x ys

-- | The set of rows of a list.
{-@ reflect elts @-}
{-@ elts :: s:[Row] -> S.Set Row / [len s] @-}
elts :: [Row] -> S.Set Row
elts [] = S.empty
elts (x : xs) = S.union (S.singleton x) (elts xs)

{-@ memb_elts :: x:Row -> s:[Row] -> { memb x s <=> S.member x (elts s) } / [len s] @-}
memb_elts :: Row -> [Row] -> ()
memb_elts _ [] = ()
memb_elts x (_ : ys) = memb_elts x ys

-- | Two ledgers laid end to end.
{-@ reflect app @-}
app :: [Row] -> [Row] -> [Row]
app [] ys = ys
app (x : xs) ys = x : app xs ys

{-@ elts_app :: xs:[Row] -> ys:[Row] -> { elts (app xs ys) == S.union (elts xs) (elts ys) } @-}
elts_app :: [Row] -> [Row] -> ()
elts_app [] _ = ()
elts_app (_ : xs) ys = elts_app xs ys

-- * Attempts and dominance

-- | An attempt: the obligations it covers, its evidence grade and the landed work it kept.
data Attempt = Attempt
  { obligations :: S.Set Int
  , grade :: EvidenceForm
  , landed :: [Row]
  }

{-@ data Attempt = Attempt {obligations :: S.Set Int, grade :: EvidenceForm, landed :: [Row]} @-}

-- | a dominates b: it covers b's obligations, its grade is at least b's and its landed work contains b's.
{-@ reflect dominates @-}
dominates :: Attempt -> Attempt -> Bool
dominates a b =
  S.isSubsetOf (obligations b) (obligations a)
    && gradeLe (grade b) (grade a)
    && S.isSubsetOf (elts (landed b)) (elts (landed a))

-- | Law 1, reflexivity.
{-@ dominance_refl :: a:Attempt -> { dominates a a } @-}
dominance_refl :: Attempt -> ()
dominance_refl a = gradeLe_refl (grade a)

-- | Law 1, transitivity.
{-@ dominance_trans :: a:Attempt -> b:Attempt -> c:Attempt -> { dominates a b && dominates b c => dominates a c } @-}
dominance_trans :: Attempt -> Attempt -> Attempt -> ()
dominance_trans a b c = gradeLe_trans (grade c) (grade b) (grade a)

-- | Law 1, antisymmetry: the same obligations, the same grade and the same rows of landed work.
{-@ dominance_antisym :: a:Attempt -> b:Attempt
      -> { dominates a b && dominates b a
           => (obligations a == obligations b && grade a == grade b && elts (landed a) == elts (landed b)) } @-}
dominance_antisym :: Attempt -> Attempt -> ()
dominance_antisym a b = gradeLe_antisym (grade a) (grade b)

-- | Law 1: dominance is a partial order.
{-@ dominance_partial_order :: a:Attempt -> b:Attempt -> c:Attempt
      -> { dominates a a && (dominates a b && dominates b c => dominates a c)
           && (dominates a b && dominates b a
               => (obligations a == obligations b && grade a == grade b && elts (landed a) == elts (landed b))) } @-}
dominance_partial_order :: Attempt -> Attempt -> Attempt -> ()
dominance_partial_order a b c = dominance_refl a &&& dominance_trans a b c &&& dominance_antisym a b

-- | The family join: union of obligations, the stronger grade, union of landed work.
{-@ reflect join @-}
join :: Attempt -> Attempt -> Attempt
join a b =
  Attempt
    (S.union (obligations a) (obligations b))
    (evJoin (grade a) (grade b))
    (app (landed a) (landed b))

-- | Law 2, upper bound.
{-@ family_join_ub :: a:Attempt -> b:Attempt -> { dominates (join a b) a && dominates (join a b) b } @-}
family_join_ub :: Attempt -> Attempt -> ()
family_join_ub a b = evJoin_ub (grade a) (grade b) &&& elts_app (landed a) (landed b)

-- | Law 2, least upper bound.
{-@ family_join_lub :: a:Attempt -> b:Attempt -> c:Attempt
      -> { dominates c a && dominates c b => dominates c (join a b) } @-}
family_join_lub :: Attempt -> Attempt -> Attempt -> ()
family_join_lub a b c = evJoin_lub (grade a) (grade b) (grade c) &&& elts_app (landed a) (landed b)

-- | Law 2, monotonicity of the join.
{-@ family_join_monotone :: a:Attempt -> a':Attempt -> b:Attempt
      -> { dominates a' a => dominates (join a' b) (join a b) } @-}
family_join_monotone :: Attempt -> Attempt -> Attempt -> ()
family_join_monotone a a' b =
  evJoin_ub (grade a') (grade b)
    &&& gradeLe_trans (grade a) (grade a') (evJoin (grade a') (grade b))
    &&& evJoin_lub (grade a) (grade b) (evJoin (grade a') (grade b))
    &&& elts_app (landed a') (landed b)
    &&& elts_app (landed a) (landed b)

-- | Law 2, the ledger fold: the elements of two ledgers laid end to end are the union of their elements.
{-@ fold_append_join :: xs:[Row] -> ys:[Row] -> { S.listElts (app xs ys) == S.union (S.listElts xs) (S.listElts ys) } @-}
fold_append_join :: [Row] -> [Row] -> ()
fold_append_join [] _ = ()
fold_append_join (_ : xs) ys = fold_append_join xs ys

-- | Law 2: the family join is the least upper bound in dominance (a join semilattice), it is monotone, and the
-- elements of two ledgers laid end to end are the union of their elements.
{-@ family_join_semilattice :: a:Attempt -> a':Attempt -> b:Attempt -> c:Attempt -> xs:[Row] -> ys:[Row]
      -> { dominates (join a b) a && dominates (join a b) b
           && (dominates c a && dominates c b => dominates c (join a b))
           && (dominates a' a => dominates (join a' b) (join a b))
           && S.listElts (app xs ys) == S.union (S.listElts xs) (S.listElts ys) } @-}
family_join_semilattice :: Attempt -> Attempt -> Attempt -> Attempt -> [Row] -> [Row] -> ()
family_join_semilattice a a' b c xs ys =
  family_join_ub a b &&& family_join_lub a b c &&& family_join_monotone a a' b &&& fold_append_join xs ys

-- * Routes and the work-kept barrier

-- | The three routes of the family sort: fold ledger rows, cite landed work, resume from kept work.
data Route = RFold [Row] | RCite [Row] | RResume [Row]

{-@ reflect added @-}
added :: Route -> [Row]
added (RFold w) = w
added (RCite w) = w
added (RResume w) = w

{-@ reflect apply @-}
apply :: Route -> [Row] -> [Row]
apply r s = app s (added r)

{-@ reflect applyAll @-}
applyAll :: [Route] -> [Row] -> [Row]
applyAll [] s = s
applyAll (r : rs) s = applyAll rs (apply r s)

-- | Law 3, one route keeps the work it starts with.
{-@ route_inflationary :: r:Route -> s:[Row] -> { S.isSubsetOf (elts s) (elts (apply r s)) } @-}
route_inflationary :: Route -> [Row] -> ()
route_inflationary r s = elts_app s (added r)

-- | Law 3, the safe set (the start is kept) is forward invariant under every composite of routes.
{-@ kept_start_invariant :: start:[Row] -> rs:[Route] -> s:[Row]
      -> { S.isSubsetOf (elts start) (elts s) => S.isSubsetOf (elts start) (elts (applyAll rs s)) } @-}
kept_start_invariant :: [Row] -> [Route] -> [Row] -> ()
kept_start_invariant _ [] _ = ()
kept_start_invariant start (r : rs) s = elts_app s (added r) &&& kept_start_invariant start rs (apply r s)

-- | Law 3: every route and every composite of routes keeps the work it starts with (the composite case is the
-- invariant with the start taken as the state itself), so the safe set is forward invariant.
{-@ route_barrier_invariant :: r:Route -> start:[Row] -> rs:[Route] -> s:[Row]
      -> { S.isSubsetOf (elts s) (elts (apply r s)) && S.isSubsetOf (elts s) (elts (applyAll rs s))
           && (S.isSubsetOf (elts start) (elts s) => S.isSubsetOf (elts start) (elts (applyAll rs s))) } @-}
route_barrier_invariant :: Route -> [Row] -> [Route] -> [Row] -> ()
route_barrier_invariant r start rs s = route_inflationary r s &&& kept_start_invariant s rs s &&& kept_start_invariant start rs s

-- * The count of distinct kept rows

-- | The number of distinct rows of a list: the Lean Finset card of the same rows.
{-@ reflect card @-}
{-@ card :: s:[Row] -> Nat / [len s] @-}
card :: [Row] -> Int
card [] = 0
card (x : xs) = if memb x xs then card xs else 1 + card xs

-- | A count is never negative.
{-@ card_nonneg :: s:[Row] -> { 0 <= card s } / [len s] @-}
card_nonneg :: [Row] -> ()
card_nonneg [] = ()
card_nonneg (_ : xs) = card_nonneg xs

-- | The rows of t in s (Lean t ∩ s).
{-@ reflect keepIn @-}
{-@ keepIn :: t:[Row] -> [Row] -> [Row] / [len t] @-}
keepIn :: [Row] -> [Row] -> [Row]
keepIn [] _ = []
keepIn (y : ys) s = if memb y s then y : keepIn ys s else keepIn ys s

-- | The rows of t not in s (Lean t \ s).
{-@ reflect keepOut @-}
{-@ keepOut :: t:[Row] -> [Row] -> [Row] / [len t] @-}
keepOut :: [Row] -> [Row] -> [Row]
keepOut [] _ = []
keepOut (y : ys) s = if memb y s then keepOut ys s else y : keepOut ys s

{-@ elts_keepIn :: t:[Row] -> s:[Row] -> { elts (keepIn t s) == S.intersection (elts t) (elts s) } / [len t] @-}
elts_keepIn :: [Row] -> [Row] -> ()
elts_keepIn [] _ = ()
elts_keepIn (y : ys) s
  | memb y s = memb_elts y s &&& elts_keepIn ys s
  | otherwise = memb_elts y s &&& elts_keepIn ys s

{-@ elts_keepOut :: t:[Row] -> s:[Row] -> { elts (keepOut t s) == S.difference (elts t) (elts s) } / [len t] @-}
elts_keepOut :: [Row] -> [Row] -> ()
elts_keepOut [] _ = ()
elts_keepOut (y : ys) s
  | memb y s = memb_elts y s &&& elts_keepOut ys s
  | otherwise = memb_elts y s &&& elts_keepOut ys s

-- | A list holding a row counts at least one row.
{-@ card_pos :: x:Row -> l:[Row] -> { S.member x (elts l) => 1 <= card l } / [len l] @-}
card_pos :: Row -> [Row] -> ()
card_pos _ [] = ()
card_pos _ (y : ys)
  | memb y ys = memb_elts y ys &&& card_pos y ys
  | otherwise = card_nonneg ys

-- | A list of rows splits into the rows in s and the rows not in s.
{-@ card_partition :: t:[Row] -> s:[Row] -> { card t == card (keepIn t s) + card (keepOut t s) } / [len t] @-}
card_partition :: [Row] -> [Row] -> ()
card_partition [] _ = ()
card_partition (y : ys) s
  | memb y s = facts
  | otherwise = facts
  where
    facts =
      card_partition ys s &&& elts_keepIn ys s &&& elts_keepOut ys s &&& memb_elts y (keepIn ys s)
        &&& memb_elts y (keepOut ys s) &&& memb_elts y ys &&& memb_elts y s

-- | A list whose rows lie in another has no more distinct rows.
{-@ card_sub :: s:[Row] -> t:[Row] -> { S.isSubsetOf (elts s) (elts t) => card s <= card t } / [len s] @-}
card_sub :: [Row] -> [Row] -> ()
card_sub [] t = card_nonneg t
card_sub (x : xs) t
  | memb x xs = card_sub xs t
  | otherwise =
      memb_elts x xs &&& card_sub xs (keepOut t [x]) &&& elts_keepOut t [x] &&& card_partition t [x]
        &&& elts_keepIn t [x] &&& card_pos x (keepIn t [x])

-- | Lists with the same rows have the same count.
{-@ card_same :: s:[Row] -> t:[Row] -> { elts s == elts t => card s == card t } @-}
card_same :: [Row] -> [Row] -> ()
card_same s t = card_sub s t &&& card_sub t s

-- | |s ++ t| = |s| + |t \ s|.
{-@ card_app :: s:[Row] -> t:[Row] -> { card (app s t) == card s + card (keepOut t s) } @-}
card_app :: [Row] -> [Row] -> ()
card_app s t =
  card_partition (app s t) s &&& elts_app s t &&& elts_keepIn (app s t) s &&& elts_keepOut (app s t) s
    &&& elts_keepOut t s &&& card_same (keepIn (app s t) s) s &&& card_same (keepOut (app s t) s) (keepOut t s)

-- | |t| = |t \ s| + |s ∩ t|.
{-@ card_sdiff_inter :: s:[Row] -> t:[Row] -> { card t == card (keepOut t s) + card (keepIn s t) } @-}
card_sdiff_inter :: [Row] -> [Row] -> ()
card_sdiff_inter s t =
  card_partition t s &&& elts_keepIn t s &&& elts_keepIn s t &&& card_same (keepIn t s) (keepIn s t)

-- | Fixture: three rows with one repeated count two, as the Lean Finset of the same rows.
{-@ reflect fixtureRows @-}
fixtureRows :: [Row]
fixtureRows = (1, []) : (2, 1 : []) : (1, []) : []

{-@ card_fixture :: { card fixtureRows == 2 } @-}
card_fixture :: ()
card_fixture = ()

-- * The account of a route step

-- | A step's account: work newly kept and work redone.
data Account = Account {newlyKept :: Int, redone :: Int}

{-@ data Account = Account {newlyKept :: Nat, redone :: Nat} @-}

{-@ reflect workIn @-}
workIn :: Account -> Int
workIn a = newlyKept a + redone a

{-@ reflect chain @-}
chain :: Account -> Account -> Account
chain a b = Account (newlyKept a + newlyKept b) (redone a + redone b)

-- | Law 4, one step: dF + D = W_in with D >= 0, so dF <= W_in.
{-@ account_one_inequality :: a:Account
      -> { newlyKept a + redone a == workIn a && newlyKept a <= workIn a } @-}
account_one_inequality :: Account -> ()
account_one_inequality (Account _ _) = ()

-- | Law 4, composition: accounts add.
{-@ account_chain :: a:Account -> b:Account
      -> { workIn (chain a b) == workIn a + workIn b
           && newlyKept (chain a b) == newlyKept a + newlyKept b
           && redone (chain a b) == redone a + redone b } @-}
account_chain :: Account -> Account -> ()
account_chain _ _ = ()

{-@ reflect keptAfter @-}
keptAfter :: Int -> [Account] -> Int
keptAfter k [] = k
keptAfter k (a : as) = keptAfter (k + newlyKept a) as

-- | Law 4, the work kept never falls below the start.
{-@ kept_floor :: start:Int -> kept:Int -> as:[Account] -> { start <= kept => start <= keptAfter kept as } @-}
kept_floor :: Int -> Int -> [Account] -> ()
kept_floor _ _ [] = ()
kept_floor start kept (a@(Account _ _) : as) = kept_floor start (kept + newlyKept a) as

-- | Law 4: dF + D = W_in with D >= 0, so dF <= W_in; accounts add under composition; the work kept never falls
-- below the start.
{-@ route_account_one_inequality :: a:Account -> b:Account -> start:Int -> kept:Int -> as:[Account]
      -> { newlyKept a + redone a == workIn a && newlyKept a <= workIn a
           && workIn (chain a b) == workIn a + workIn b
           && newlyKept (chain a b) == newlyKept a + newlyKept b
           && redone (chain a b) == redone a + redone b
           && (start <= kept => start <= keptAfter kept as) } @-}
route_account_one_inequality :: Account -> Account -> Int -> Int -> [Account] -> ()
route_account_one_inequality a b start kept as =
  account_one_inequality a &&& account_chain a b &&& kept_floor start kept as

-- * HodgeRank on a curl-free family

-- | Law 5: a flow curl-free on every triangle is skew and equals the gradient of its potential from the base o.
{-@ hodge_gradient_exact :: y:(Attempt -> Attempt -> Int) -> o:Attempt -> i:Attempt -> j:Attempt
      -> (p:Attempt -> q:Attempt -> r:Attempt -> { y p q + y q r == y p r })
      -> { y i i == 0 && y i j + y j i == 0 && y i j == y o j - y o i } @-}
hodge_gradient_exact
  :: (Attempt -> Attempt -> Int) -> Attempt -> Attempt -> Attempt -> (Attempt -> Attempt -> Attempt -> ()) -> ()
hodge_gradient_exact _ o i j curl = curl i i i &&& curl i j i &&& curl o i j

-- | Law 5: the potential orders attempts consistently with dominance, strictly along strict dominance.
{-@ hodge_potential_monotone :: y:(Attempt -> Attempt -> Int) -> o:Attempt -> a:Attempt -> b:Attempt
      -> (p:Attempt -> q:Attempt -> r:Attempt -> { y p q + y q r == y p r })
      -> (p:Attempt -> q:Attempt -> { dominates q p => 0 <= y p q })
      -> (p:Attempt -> q:Attempt -> { dominates q p && not (dominates p q) => 0 < y p q })
      -> { (dominates b a => y o a <= y o b) && (dominates b a && not (dominates a b) => y o a < y o b) } @-}
hodge_potential_monotone
  :: (Attempt -> Attempt -> Int)
  -> Attempt
  -> Attempt
  -> Attempt
  -> (Attempt -> Attempt -> Attempt -> ())
  -> (Attempt -> Attempt -> ())
  -> (Attempt -> Attempt -> ())
  -> ()
hodge_potential_monotone _ o a b curl mono strict = curl o a b &&& mono a b &&& strict a b

-- | Law 5: a curl-free flow is skew and the gradient of its potential from o, and the potential orders attempts
-- consistently with dominance (strictly along strict dominance).
{-@ hodge_gradient_consistent :: y:(Attempt -> Attempt -> Int) -> o:Attempt -> a:Attempt -> b:Attempt
      -> (p:Attempt -> q:Attempt -> r:Attempt -> { y p q + y q r == y p r })
      -> (p:Attempt -> q:Attempt -> { dominates q p => 0 <= y p q })
      -> (p:Attempt -> q:Attempt -> { dominates q p && not (dominates p q) => 0 < y p q })
      -> { y a a == 0 && y a b + y b a == 0 && y a b == y o b - y o a
           && (dominates b a => y o a <= y o b) && (dominates b a && not (dominates a b) => y o a < y o b) } @-}
hodge_gradient_consistent
  :: (Attempt -> Attempt -> Int)
  -> Attempt
  -> Attempt
  -> Attempt
  -> (Attempt -> Attempt -> Attempt -> ())
  -> (Attempt -> Attempt -> ())
  -> (Attempt -> Attempt -> ())
  -> ()
hodge_gradient_consistent y o a b curl mono strict =
  hodge_gradient_exact y o a b curl &&& hodge_potential_monotone y o a b curl mono strict

-- * The one inequality of a route step

-- | The account of a route on the work kept: the work it brings that was not kept, and the work it brings that was.
{-@ reflect routeAccount @-}
routeAccount :: Route -> [Row] -> Account
routeAccount r s = Account (card (keepOut (added r) s)) (card (keepIn s (added r)))

-- | A route's account is its cardinality identity: dF is the growth of the work kept and W_in the work it brings.
{-@ route_account_card :: r:Route -> s:[Row]
      -> { card (apply r s) == card s + newlyKept (routeAccount r s) && workIn (routeAccount r s) == card (added r) } @-}
route_account_card :: Route -> [Row] -> ()
route_account_card r s = card_app s (added r) &&& card_sdiff_inter s (added r)

-- | The rational of a count adds as the count adds and is never negative.
{-@ ratQ_add :: a:Int -> b:Int -> { ratQ (a + b) == ratQ a + ratQ b } @-}
ratQ_add :: Int -> Int -> ()
ratQ_add _ _ = ()

{-@ ratQ_nonneg :: a:Int -> { 0 <= a => 0 <= ratQ a } @-}
ratQ_nonneg :: Int -> ()
ratQ_nonneg _ = ()

-- | One thermodynamic step: k_B T of its bath, free-energy change, work in and information (nats).
data Step = Step {sKBT :: QNum, sDeltaF :: QNum, sWIn :: QNum, sInfoI :: QNum}

{-@ data Step = Step {sKBT :: QNum, sDeltaF :: QNum, sWIn :: QNum, sInfoI :: QNum} @-}

-- | The second law as one inequality.
{-@ reflect oneInequality @-}
oneInequality :: Step -> Bool
oneInequality st = sDeltaF st <= sWIn st + sKBT st * sInfoI st

-- | Sequential composition at the first step's k_B T: free energy, work and information add.
{-@ reflect chainStep @-}
chainStep :: Step -> Step -> Step
chainStep a b = Step (sKBT a) (sDeltaF a + sDeltaF b) (sWIn a + sWIn b) (sInfoI a + sInfoI b)

-- | Chaining: admissible steps at a common k_B T compose.
{-@ oneInequality_chain :: a:Step -> b:Step
      -> { sKBT a == sKBT b && oneInequality a && oneInequality b => oneInequality (chainStep a b) } @-}
oneInequality_chain :: Step -> Step -> ()
oneInequality_chain _ _ = ()

-- | A route's step of the one inequality at k_B T: dF the growth of the work kept, W_in the work brought, I = 0.
{-@ reflect routeStep @-}
routeStep :: QNum -> Route -> [Row] -> Step
routeStep kT r s = Step kT (ratQ (card (apply r s)) - ratQ (card s)) (ratQ (card (added r))) (ratQ 0)

{-@ route_step_one :: kT:QNum -> r:Route -> s:[Row]
      -> { oneInequality (routeStep kT r s)
           && sWIn (routeStep kT r s) - sDeltaF (routeStep kT r s) == ratQ (redone (routeAccount r s)) } @-}
route_step_one :: QNum -> Route -> [Row] -> ()
route_step_one _ r s =
  route_account_card r s &&& ratQ_add (card s) nk &&& ratQ_add nk rd &&& ratQ_nonneg rd
    &&& card_nonneg (keepIn s (added r)) &&& ratQ_zero
  where
    nk = newlyKept (routeAccount r s)
    rd = redone (routeAccount r s)

-- | A route's step satisfies the one inequality dF <= W_in + k_B T I at I = 0, with slack the work redone, and two
-- route steps at one k_B T chain by oneInequality_chain.
{-@ route_step_oneInequality :: kT:QNum -> r:Route -> s:[Row] -> r1:Route -> r2:Route -> s1:[Row] -> s2:[Row]
      -> { oneInequality (routeStep kT r s)
           && sWIn (routeStep kT r s) - sDeltaF (routeStep kT r s) == ratQ (redone (routeAccount r s))
           && oneInequality (chainStep (routeStep kT r1 s1) (routeStep kT r2 s2)) } @-}
route_step_oneInequality :: QNum -> Route -> [Row] -> Route -> Route -> [Row] -> [Row] -> ()
route_step_oneInequality kT r s r1 r2 s1 s2 =
  route_step_one kT r s &&& route_step_one kT r1 s1 &&& route_step_one kT r2 s2
    &&& oneInequality_chain (routeStep kT r1 s1) (routeStep kT r2 s2)

-- | The flow of work kept, Y a b = |landed b| - |landed a|, is curl-free and non-negative along dominance, so Law 5
-- ranks attempts by it consistently with dominance.
{-@ workFlow_curl_free_and_monotone :: i:Attempt -> j:Attempt -> k:Attempt -> a:Attempt -> b:Attempt
      -> { (card (landed j) - card (landed i)) + (card (landed k) - card (landed j)) == card (landed k) - card (landed i)
           && (dominates b a => 0 <= card (landed b) - card (landed a)) } @-}
workFlow_curl_free_and_monotone :: Attempt -> Attempt -> Attempt -> Attempt -> Attempt -> ()
workFlow_curl_free_and_monotone _ _ _ a b = card_sub (landed a) (landed b)
