-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
-- |
-- Twin of Lean/WorkKept.lean, Coq/WorkKept.v and Agda/WorkKept.agda: the laws the family sort of failed attempts
-- relies on. Each law is a LiquidHaskell proof (checked when the cabal library liquid-twins builds). An attempt
-- carries the obligations it covers, its evidence grade (the meet order of UMST.EvidenceFormMeet) and the landed work
-- it kept; obligations and landed work are Data.Set values, so subset and union are the SMT set theory. (1) Dominance
-- is a partial order. (2) The family join is the least upper bound in dominance and is monotone, and the elements of
-- two ledgers laid end to end are the union of their elements. (3) Every route and every composite of routes keeps
-- the work it starts with. (4) A step's account has dF + D = W_in with D >= 0, accounts add under composition and
-- the work kept stays above the start. (5) A curl-free comparison flow is skew and the gradient of its potential,
-- which orders attempts consistently with dominance.
module WorkKept where

import qualified Data.Set as S
import UMST.EvidenceFormMeet (EvidenceForm (..), meet, meet_associative, meet_commutative, meet_idempotent, rank)
import UMST.OwnershipFlow (evJoin)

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

-- * Attempts and dominance

-- | An attempt: the obligations it covers, its evidence grade and the landed work it kept.
data Attempt = Attempt
  { obligations :: S.Set Int
  , grade :: EvidenceForm
  , landed :: S.Set Row
  }

{-@ data Attempt = Attempt {obligations :: S.Set Int, grade :: EvidenceForm, landed :: S.Set Row} @-}

-- | a dominates b: it covers b's obligations, its grade is at least b's and its landed work contains b's.
{-@ reflect dominates @-}
dominates :: Attempt -> Attempt -> Bool
dominates a b =
  S.isSubsetOf (obligations b) (obligations a)
    && gradeLe (grade b) (grade a)
    && S.isSubsetOf (landed b) (landed a)

-- | Law 1, reflexivity.
{-@ dominance_refl :: a:Attempt -> { dominates a a } @-}
dominance_refl :: Attempt -> ()
dominance_refl a = gradeLe_refl (grade a)

-- | Law 1, transitivity.
{-@ dominance_trans :: a:Attempt -> b:Attempt -> c:Attempt -> { dominates a b && dominates b c => dominates a c } @-}
dominance_trans :: Attempt -> Attempt -> Attempt -> ()
dominance_trans a b c = gradeLe_trans (grade c) (grade b) (grade a)

-- | Law 1, antisymmetry: the same obligations, the same grade and the same landed work.
{-@ dominance_antisym :: a:Attempt -> b:Attempt
      -> { dominates a b && dominates b a
           => (obligations a == obligations b && grade a == grade b && landed a == landed b) } @-}
dominance_antisym :: Attempt -> Attempt -> ()
dominance_antisym a b = gradeLe_antisym (grade a) (grade b)

-- | Law 1: dominance is a partial order.
{-@ dominance_partial_order :: a:Attempt -> b:Attempt -> c:Attempt
      -> { dominates a a && (dominates a b && dominates b c => dominates a c)
           && (dominates a b && dominates b a
               => (obligations a == obligations b && grade a == grade b && landed a == landed b)) } @-}
dominance_partial_order :: Attempt -> Attempt -> Attempt -> ()
dominance_partial_order a b c = dominance_refl a &&& dominance_trans a b c &&& dominance_antisym a b

-- | The family join: union of obligations, the stronger grade, union of landed work.
{-@ reflect join @-}
join :: Attempt -> Attempt -> Attempt
join a b =
  Attempt
    (S.union (obligations a) (obligations b))
    (evJoin (grade a) (grade b))
    (S.union (landed a) (landed b))

-- | Law 2, upper bound.
{-@ family_join_ub :: a:Attempt -> b:Attempt -> { dominates (join a b) a && dominates (join a b) b } @-}
family_join_ub :: Attempt -> Attempt -> ()
family_join_ub a b = evJoin_ub (grade a) (grade b)

-- | Law 2, least upper bound.
{-@ family_join_lub :: a:Attempt -> b:Attempt -> c:Attempt
      -> { dominates c a && dominates c b => dominates c (join a b) } @-}
family_join_lub :: Attempt -> Attempt -> Attempt -> ()
family_join_lub a b c = evJoin_lub (grade a) (grade b) (grade c)

-- | Law 2, monotonicity of the join.
{-@ family_join_monotone :: a:Attempt -> a':Attempt -> b:Attempt
      -> { dominates a' a => dominates (join a' b) (join a b) } @-}
family_join_monotone :: Attempt -> Attempt -> Attempt -> ()
family_join_monotone a a' b =
  evJoin_ub (grade a') (grade b)
    &&& gradeLe_trans (grade a) (grade a') (evJoin (grade a') (grade b))
    &&& evJoin_lub (grade a) (grade b) (evJoin (grade a') (grade b))

-- | Two ledgers laid end to end.
{-@ reflect app @-}
app :: [Row] -> [Row] -> [Row]
app [] ys = ys
app (x : xs) ys = x : app xs ys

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
data Route = RFold (S.Set Row) | RCite (S.Set Row) | RResume (S.Set Row)

{-@ reflect added @-}
added :: Route -> S.Set Row
added (RFold w) = w
added (RCite w) = w
added (RResume w) = w

{-@ reflect apply @-}
apply :: Route -> S.Set Row -> S.Set Row
apply r s = S.union s (added r)

{-@ reflect applyAll @-}
applyAll :: [Route] -> S.Set Row -> S.Set Row
applyAll [] s = s
applyAll (r : rs) s = applyAll rs (apply r s)

-- | Law 3, one route keeps the work it starts with.
{-@ route_inflationary :: r:Route -> s:S.Set Row -> { S.isSubsetOf s (apply r s) } @-}
route_inflationary :: Route -> S.Set Row -> ()
route_inflationary _ _ = ()

-- | Law 3, the safe set (the start is kept) is forward invariant under every composite of routes.
{-@ kept_start_invariant :: start:S.Set Row -> rs:[Route] -> s:S.Set Row
      -> { S.isSubsetOf start s => S.isSubsetOf start (applyAll rs s) } @-}
kept_start_invariant :: S.Set Row -> [Route] -> S.Set Row -> ()
kept_start_invariant _ [] _ = ()
kept_start_invariant start (r : rs) s = kept_start_invariant start rs (apply r s)

-- | Law 3: every route and every composite of routes keeps the work it starts with (the composite case is the
-- invariant with the start taken as the state itself), so the safe set is forward invariant.
{-@ route_barrier_invariant :: r:Route -> start:S.Set Row -> rs:[Route] -> s:S.Set Row
      -> { S.isSubsetOf s (apply r s) && S.isSubsetOf s (applyAll rs s)
           && (S.isSubsetOf start s => S.isSubsetOf start (applyAll rs s)) } @-}
route_barrier_invariant :: Route -> S.Set Row -> [Route] -> S.Set Row -> ()
route_barrier_invariant r start rs s = route_inflationary r s &&& kept_start_invariant s rs s &&& kept_start_invariant start rs s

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
