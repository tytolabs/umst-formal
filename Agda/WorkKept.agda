-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- UMST-Formal: WorkKept.agda
--
-- Twin of Lean/WorkKept.lean and Coq/WorkKept.v: the laws the family sort of failed attempts relies on. An attempt
-- carries the obligations it covers, its evidence grade and the landed work it kept (a GSetFold state); sets are
-- lists compared by membership.
--   (1) dominance is a partial order, antisymmetric up to the same members and the same grade;
--   (2) the family join is the least upper bound in dominance, is monotone, and the landed work of a join of two
--       ledger folds holds the rows of the fold of the ledgers laid end to end;
--   (3) every route and every composite of routes keeps the work it starts with;
--   (4) a step's account has ΔF + D = W_in with D ≥ 0, accounts add under composition and the work kept stays
--       above the start;
--   (5) a curl-free comparison flow is skew and the gradient of its potential, which orders attempts consistently
--       with dominance.
-- The work kept is counted by card, the number of distinct rows of a list (by the decidable equality of rows), which
-- is the Lean Finset card of the same rows: a route step satisfies the one inequality with slack the work redone, and
-- the flow of work kept is curl-free and non-negative along dominance.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module WorkKept where

open import Data.Bool using (Bool; true; false; if_then_else_; not)
import Data.Integer as Int
open import Data.Integer using (ℤ; 0ℤ; -_) renaming (_+_ to _+ℤ_; _-_ to _-ℤ_; _≤_ to _≤ℤ_; _<_ to _<ℤ_)
open import Data.Integer.Properties using (+-monoʳ-≤; +-monoʳ-<)
  renaming (+-comm to +ℤ-comm; +-assoc to +ℤ-assoc; +-identityʳ to +ℤ-identityʳ; +-inverseʳ to +ℤ-inverseʳ)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; foldl)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.Integer.Properties using (i≤j⇒0≤j-i)
import Data.Integer.Solver as ℤS
open import Data.List.Properties using () renaming (≡-dec to List-≡-dec)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _≤?_; _≟_; z≤n; s≤s)
open import Data.Nat.Properties using (≰⇒≥; m≤m+n; ≤-trans; +-assoc; +-comm; ≤-antisym; +-suc)
  renaming (+-mono-≤ to +ℕ-mono-≤)
open import Data.Product using (_×_; _,_; proj₁; proj₂; map₁)
open import Data.Product.Properties using () renaming (≡-dec to ×-≡-dec)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ) renaming (_+_ to _+q_; _-_ to _-q_; _*_ to _*q_; _≤_ to _≤q_)
import Data.Rational.Properties as ℚP
import Data.Rational.Solver as ℚS
open import Data.Sum using (inj₁; inj₂; [_,_]′)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂; module ≡-Reasoning)
open import Relation.Nullary using (¬_; yes; no; Dec; does)

open import EvidenceFormMeet using (EvidenceForm; rank; meet; meet-idempotent; meet-commutative; meet-associative)
import GSetFold as G
import OneInequalitySecondLaw as O
open import OwnershipFlow using (module EvidenceProduct)

------------------------------------------------------------------------
-- The grade order of the evidence meet

gradeLe : EvidenceForm → EvidenceForm → Set
gradeLe b a = meet b a ≡ b

gradeLe-refl : ∀ a → gradeLe a a
gradeLe-refl a = meet-idempotent a

gradeLe-trans : ∀ {a b c} → gradeLe a b → gradeLe b c → gradeLe a c
gradeLe-trans {a} {b} {c} h₁ h₂ = begin
  meet a c          ≡⟨ cong (λ x → meet x c) (sym h₁) ⟩
  meet (meet a b) c ≡⟨ meet-associative a b c ⟩
  meet a (meet b c) ≡⟨ cong (meet a) h₂ ⟩
  meet a b          ≡⟨ h₁ ⟩
  a                 ∎
  where open ≡-Reasoning

gradeLe-antisym : ∀ {a b} → gradeLe a b → gradeLe b a → a ≡ b
gradeLe-antisym {a} {b} h₁ h₂ = trans (sym h₁) (trans (meet-commutative a b) h₂)

-- The join of two grades is OwnershipFlow's ejoin, the stronger of the two forms (it does not depend on the owner
-- type, here ℕ).
open EvidenceProduct {C = ℕ} _≟_ using () renaming (ejoin to gradeJoin)

meet-le : ∀ a b → rank a ≤ rank b → meet a b ≡ a
meet-le a b h with rank a ≤? rank b
... | yes _ = refl
... | no ¬h = ⊥-elim (¬h h)

gradeJoin-ub : ∀ a b → gradeLe a (gradeJoin a b) × gradeLe b (gradeJoin a b)
gradeJoin-ub a b with rank a ≤? rank b
... | yes h = meet-le a b h , meet-idempotent b
... | no ¬h = meet-idempotent a , meet-le b a (≰⇒≥ ¬h)

gradeJoin-lub : ∀ a b c → gradeLe a c → gradeLe b c → gradeLe (gradeJoin a b) c
gradeJoin-lub a b c ha hb with rank a ≤? rank b
... | yes _ = hb
... | no  _ = ha

------------------------------------------------------------------------
-- Attempts and dominance

sub : ∀ {A : Set} → List A → List A → Set
sub s t = ∀ {x} → x ∈ s → x ∈ t

record Attempt : Set where
  constructor attempt
  field
    obligations : List ℕ
    grade       : EvidenceForm
    landed      : List G.Row
open Attempt

-- a dominates b: it covers b's obligations, its grade is at least b's and its landed work contains b's.
Dominates : Attempt → Attempt → Set
Dominates a b = sub (obligations b) (obligations a) × gradeLe (grade b) (grade a) × sub (landed b) (landed a)

dominates-refl : ∀ a → Dominates a a
dominates-refl a = (λ m → m) , gradeLe-refl (grade a) , (λ m → m)

dominates-trans : ∀ {a b c} → Dominates a b → Dominates b c → Dominates a c
dominates-trans (o₁ , g₁ , l₁) (o₂ , g₂ , l₂) = (λ m → o₁ (o₂ m)) , gradeLe-trans g₂ g₁ , (λ m → l₁ (l₂ m))

-- Law 1: dominance is a partial order (antisymmetric up to the same members and the same grade).
dominance-partial-order :
  (∀ a → Dominates a a) ×
  (∀ a b c → Dominates a b → Dominates b c → Dominates a c) ×
  (∀ a b → Dominates a b → Dominates b a →
     (sub (obligations a) (obligations b) × sub (obligations b) (obligations a)) × grade a ≡ grade b ×
     (sub (landed a) (landed b) × sub (landed b) (landed a)))
dominance-partial-order =
  dominates-refl ,
  (λ _ _ _ → dominates-trans) ,
  (λ { _ _ (o₁ , g₁ , l₁) (o₂ , g₂ , l₂) → (o₂ , o₁) , gradeLe-antisym g₂ g₁ , (l₂ , l₁) })

-- The family join: union of obligations, the stronger grade, union of landed work.
join : Attempt → Attempt → Attempt
join a b = attempt (obligations a ++ obligations b) (gradeJoin (grade a) (grade b)) (landed a ++ landed b)

join-ub : ∀ a b → Dominates (join a b) a × Dominates (join a b) b
join-ub a b =
  ((λ m → ∈-++⁺ˡ m) , proj₁ (gradeJoin-ub (grade a) (grade b)) , (λ m → ∈-++⁺ˡ m)) ,
  ((λ m → ∈-++⁺ʳ (obligations a) m) , proj₂ (gradeJoin-ub (grade a) (grade b)) , (λ m → ∈-++⁺ʳ (landed a) m))

join-lub : ∀ a b c → Dominates c a → Dominates c b → Dominates c (join a b)
join-lub a b c (oa , ga , la) (ob , gb , lb) =
  (λ m → [ oa , ob ]′ (∈-++⁻ (obligations a) m)) ,
  gradeJoin-lub (grade a) (grade b) (grade c) ga gb ,
  (λ m → [ la , lb ]′ (∈-++⁻ (landed a) m))

-- Law 2: the family join is the least upper bound in dominance (a join semilattice), it is monotone, and the landed
-- work of the join of two ledger folds holds the rows of the fold of the ledgers laid end to end.
family-join-semilattice :
  (∀ a b → Dominates (join a b) a × Dominates (join a b) b) ×
  (∀ a b c → Dominates c a → Dominates c b → Dominates c (join a b)) ×
  (∀ a a' b → Dominates a' a → Dominates (join a' b) (join a b)) ×
  (∀ a b xs ys → landed a G.≈ G.fold xs → landed b G.≈ G.fold ys → landed (join a b) G.≈ G.fold (xs ++ ys))
family-join-semilattice = join-ub , join-lub , mono , ledger
  where
    mono : ∀ a a' b → Dominates a' a → Dominates (join a' b) (join a b)
    mono a a' b h = join-lub a b (join a' b) (dominates-trans (proj₁ (join-ub a' b)) h) (proj₂ (join-ub a' b))

    ledger : ∀ a b xs ys → landed a G.≈ G.fold xs → landed b G.≈ G.fold ys →
             landed (join a b) G.≈ G.fold (xs ++ ys)
    ledger a b xs ys ha hb = fwd , bwd
      where
        fj = proj₁ (G.fold-append-join xs ys)

        fwd : ∀ {r} → r ∈ landed a ++ landed b → r ∈ G.fold (xs ++ ys)
        fwd m with ∈-++⁻ (landed a) m
        ... | inj₁ p = proj₂ fj (∈-++⁺ˡ (proj₁ ha p))
        ... | inj₂ p = proj₂ fj (∈-++⁺ʳ (G.fold xs) (proj₁ hb p))

        bwd : ∀ {r} → r ∈ G.fold (xs ++ ys) → r ∈ landed a ++ landed b
        bwd m with ∈-++⁻ (G.fold xs) (proj₁ fj m)
        ... | inj₁ p = ∈-++⁺ˡ (proj₂ ha p)
        ... | inj₂ p = ∈-++⁺ʳ (landed a) (proj₂ hb p)

------------------------------------------------------------------------
-- Routes and the work-kept barrier

-- The three routes of the family sort: fold ledger rows, cite landed work, resume from kept work.
data Route : Set where
  rfold   : List G.Row → Route
  rcite   : List G.Row → Route
  rresume : List G.Row → Route

added : Route → List G.Row
added (rfold rows) = G.fold rows
added (rcite w)    = w
added (rresume w)  = w

apply : Route → List G.Row → List G.Row
apply r s = s ++ added r

applyAll : List Route → List G.Row → List G.Row
applyAll rs s = foldl (λ s r → apply r s) s rs

applyAll-inflationary : ∀ rs s → sub s (applyAll rs s)
applyAll-inflationary []       s m = m
applyAll-inflationary (r ∷ rs) s m = applyAll-inflationary rs (apply r s) (∈-++⁺ˡ m)

-- Law 3: every route and every composite of routes keeps the work it starts with, so the safe set (the start is
-- kept) is forward invariant.
route-barrier-invariant :
  (∀ r s → sub s (apply r s)) ×
  (∀ rs s → sub s (applyAll rs s)) ×
  (∀ start rs s → sub start s → sub start (applyAll rs s))
route-barrier-invariant =
  (λ r s m → ∈-++⁺ˡ m) ,
  applyAll-inflationary ,
  (λ start rs s h m → applyAll-inflationary rs s (h m))

------------------------------------------------------------------------
-- The account of a route step

record Account : Set where
  constructor account
  field
    newlyKept : ℕ
    redone    : ℕ
open Account

workIn : Account → ℕ
workIn a = newlyKept a + redone a

deltaF : Account → ℕ
deltaF a = newlyKept a

dissipation : Account → ℕ
dissipation a = redone a

chain : Account → Account → Account
chain a b = account (newlyKept a + newlyKept b) (redone a + redone b)

interchange : ∀ n₁ n₂ r₁ r₂ → (n₁ + n₂) + (r₁ + r₂) ≡ (n₁ + r₁) + (n₂ + r₂)
interchange n₁ n₂ r₁ r₂ = begin
  (n₁ + n₂) + (r₁ + r₂) ≡⟨ +-assoc n₁ n₂ (r₁ + r₂) ⟩
  n₁ + (n₂ + (r₁ + r₂)) ≡⟨ cong (n₁ +_) (sym (+-assoc n₂ r₁ r₂)) ⟩
  n₁ + ((n₂ + r₁) + r₂) ≡⟨ cong (λ x → n₁ + (x + r₂)) (+-comm n₂ r₁) ⟩
  n₁ + ((r₁ + n₂) + r₂) ≡⟨ cong (n₁ +_) (+-assoc r₁ n₂ r₂) ⟩
  n₁ + (r₁ + (n₂ + r₂)) ≡⟨ sym (+-assoc n₁ r₁ (n₂ + r₂)) ⟩
  (n₁ + r₁) + (n₂ + r₂) ∎
  where open ≡-Reasoning

kept-floor : ∀ start kept (as : List Account) → start ≤ kept → start ≤ foldl (λ k a → k + deltaF a) kept as
kept-floor start kept []       h = h
kept-floor start kept (a ∷ as) h = kept-floor start (kept + deltaF a) as (≤-trans h (m≤m+n kept (deltaF a)))

-- Law 4: ΔF + D = W_in with D ≥ 0, so ΔF ≤ W_in; accounts add under composition; the work kept never falls below
-- the start.
route-account-one-inequality :
  (∀ a → deltaF a + dissipation a ≡ workIn a × deltaF a ≤ workIn a) ×
  (∀ a b → workIn (chain a b) ≡ workIn a + workIn b × deltaF (chain a b) ≡ deltaF a + deltaF b ×
     dissipation (chain a b) ≡ dissipation a + dissipation b) ×
  (∀ start kept (as : List Account) → start ≤ kept → start ≤ foldl (λ k a → k + deltaF a) kept as)
route-account-one-inequality =
  (λ a → refl , m≤m+n (newlyKept a) (redone a)) ,
  (λ a b → interchange (newlyKept a) (newlyKept b) (redone a) (redone b) , refl , refl) ,
  kept-floor

------------------------------------------------------------------------
-- The count of distinct kept rows

-- Rows have a decidable equality.
_≟R_ : (x y : G.Row) → Dec (x ≡ y)
_≟R_ = ×-≡-dec _≟_ (List-≡-dec _≟_)

eqb : G.Row → G.Row → Bool
eqb x y = does (x ≟R y)

-- Membership as a boolean.
memb : G.Row → List G.Row → Bool
memb x []       = false
memb x (y ∷ ys) = if eqb x y then true else memb x ys

-- The number of distinct rows of a list: the Lean Finset card of the same rows.
card : List G.Row → ℕ
card []       = 0
card (x ∷ xs) = if memb x xs then card xs else suc (card xs)

-- The rows a boolean test keeps, and the complement of a test.
keep : (G.Row → Bool) → List G.Row → List G.Row
keep f []       = []
keep f (x ∷ xs) = if f x then x ∷ keep f xs else keep f xs

compl : (G.Row → Bool) → G.Row → Bool
compl f x = not (f x)

-- The rows of t not in s (Lean t \ s) and the rows of s in t (Lean s ∩ t).
sdiff : List G.Row → List G.Row → List G.Row
sdiff t s = keep (compl (λ x → memb x s)) t

inter : List G.Row → List G.Row → List G.Row
inter s t = keep (λ x → memb x t) s

private
  t≢f : true ≡ false → ⊥
  t≢f ()

  not-true : ∀ b → not b ≡ true → b ≡ false
  not-true false _ = refl

  eqb-refl : ∀ x → eqb x x ≡ true
  eqb-refl x with x ≟R x
  ... | yes _ = refl
  ... | no n  = ⊥-elim (n refl)

  eqb-neq : ∀ y x → ¬ y ≡ x → compl (λ z → eqb z x) y ≡ true
  eqb-neq y x n with y ≟R x
  ... | yes e = ⊥-elim (n e)
  ... | no _  = refl

  memb-sound : ∀ x s → memb x s ≡ true → x ∈ s
  memb-sound x (y ∷ ys) h with x ≟R y
  ... | yes refl = here refl
  ... | no _     = there (memb-sound x ys h)

  memb-complete : ∀ x s → x ∈ s → memb x s ≡ true
  memb-complete x (y ∷ ys) m with x ≟R y
  memb-complete x (y ∷ ys) m          | yes _ = refl
  memb-complete x (y ∷ ys) (here e)   | no n  = ⊥-elim (n e)
  memb-complete x (y ∷ ys) (there m)  | no _  = memb-complete x ys m

  memb-absent : ∀ x s → memb x s ≡ false → ¬ x ∈ s
  memb-absent x s h m = t≢f (trans (sym (memb-complete x s m)) h)

  absent-memb : ∀ x s → ¬ x ∈ s → memb x s ≡ false
  absent-memb x s n with memb x s in h
  ... | true  = ⊥-elim (n (memb-sound x s h))
  ... | false = refl

  ∈-keep⁻ : ∀ f l {x} → x ∈ keep f l → x ∈ l × f x ≡ true
  ∈-keep⁻ f (y ∷ l) m with f y in fy
  ∈-keep⁻ f (y ∷ l) (here refl) | true  = here refl , fy
  ∈-keep⁻ f (y ∷ l) (there m)   | true  = map₁ there (∈-keep⁻ f l m)
  ∈-keep⁻ f (y ∷ l) m           | false = map₁ there (∈-keep⁻ f l m)

  ∈-keep⁺ : ∀ f l {x} → x ∈ l → f x ≡ true → x ∈ keep f l
  ∈-keep⁺ f (y ∷ l) m fx with f y in fy
  ∈-keep⁺ f (y ∷ l) (here refl) fx | true  = here refl
  ∈-keep⁺ f (y ∷ l) (there m)   fx | true  = there (∈-keep⁺ f l m fx)
  ∈-keep⁺ f (y ∷ l) (here refl) fx | false = ⊥-elim (t≢f (trans (sym fx) fy))
  ∈-keep⁺ f (y ∷ l) (there m)   fx | false = ∈-keep⁺ f l m fx

  card-∷-in : ∀ x l → x ∈ l → card (x ∷ l) ≡ card l
  card-∷-in x l m rewrite memb-complete x l m = refl

  card-∷-out : ∀ x l → ¬ x ∈ l → card (x ∷ l) ≡ suc (card l)
  card-∷-out x l n rewrite absent-memb x l n = refl

  -- A list holding a row counts at least one row.
  card-pos : ∀ x l → x ∈ l → 1 ≤ card l
  card-pos x (y ∷ l) m with memb y l in h
  ... | true  = card-pos y l (memb-sound y l h)
  ... | false = s≤s z≤n

-- A test splits the distinct rows into those it keeps and those it drops.
card-partition : ∀ f l → card l ≡ card (keep f l) + card (keep (compl f) l)
card-partition f []      = refl
card-partition f (x ∷ l) with f x in fx | memb x l in h
... | true  | true  = trans (card-partition f l)
                        (cong (_+ card (keep (compl f) l))
                          (sym (card-∷-in x (keep f l) (∈-keep⁺ f l (memb-sound x l h) fx))))
... | true  | false = trans (cong suc (card-partition f l))
                        (cong (_+ card (keep (compl f) l))
                          (sym (card-∷-out x (keep f l) (λ m → memb-absent x l h (proj₁ (∈-keep⁻ f l m))))))
... | false | true  = trans (card-partition f l)
                        (cong (card (keep f l) +_)
                          (sym (card-∷-in x (keep (compl f) l) (∈-keep⁺ (compl f) l (memb-sound x l h) (cong not fx)))))
... | false | false = trans (cong suc (card-partition f l))
                        (trans (sym (+-suc (card (keep f l)) (card (keep (compl f) l))))
                          (cong (card (keep f l) +_)
                            (sym (card-∷-out x (keep (compl f) l) (λ m → memb-absent x l h (proj₁ (∈-keep⁻ (compl f) l m)))))))

-- A list whose rows lie in another has no more distinct rows.
card-sub : ∀ s t → sub s t → card s ≤ card t
card-sub []      t h = z≤n
card-sub (x ∷ s) t h with memb x s in hm
... | true  = card-sub s t (λ m → h (there m))
... | false = subst (suc (card s) ≤_) (sym (card-partition eqx t))
                (+ℕ-mono-≤ (card-pos x (keep eqx t) (∈-keep⁺ eqx t (h (here refl)) (eqb-refl x)))
                           (card-sub s (keep (compl eqx) t) sub′))
  where
    eqx : G.Row → Bool
    eqx y = eqb y x
    sub′ : sub s (keep (compl eqx) t)
    sub′ {y} m = ∈-keep⁺ (compl eqx) t (h (there m)) (eqb-neq y x (λ { refl → memb-absent x s hm m }))

-- Lists with the same rows have the same count.
card-same : ∀ s t → sub s t → sub t s → card s ≡ card t
card-same s t h₁ h₂ = ≤-antisym (card-sub s t h₁) (card-sub t s h₂)

-- |s ++ t| = |s| + |t \ s|.
card-app : ∀ s t → card (s ++ t) ≡ card s + card (sdiff t s)
card-app s t = trans (card-partition ms (s ++ t)) (cong₂ _+_ (card-same _ _ a b) (card-same _ _ c d))
  where
    ms : G.Row → Bool
    ms x = memb x s
    a : sub (keep ms (s ++ t)) s
    a {x} m = memb-sound x s (proj₂ (∈-keep⁻ ms (s ++ t) m))
    b : sub s (keep ms (s ++ t))
    b {x} m = ∈-keep⁺ ms (s ++ t) (∈-++⁺ˡ m) (memb-complete x s m)
    c : sub (keep (compl ms) (s ++ t)) (keep (compl ms) t)
    c {x} m with ∈-keep⁻ (compl ms) (s ++ t) m
    ... | m′ , p with ∈-++⁻ s m′
    ...   | inj₁ ms′ = ⊥-elim (memb-absent x s (not-true (memb x s) p) ms′)
    ...   | inj₂ mt  = ∈-keep⁺ (compl ms) t mt p
    d : sub (keep (compl ms) t) (keep (compl ms) (s ++ t))
    d {x} m with ∈-keep⁻ (compl ms) t m
    ... | m′ , p = ∈-keep⁺ (compl ms) (s ++ t) (∈-++⁺ʳ s m′) p

-- |t| = |t \ s| + |s ∩ t|.
card-sdiff-inter : ∀ s t → card t ≡ card (sdiff t s) + card (inter s t)
card-sdiff-inter s t =
  trans (card-partition ms t)
    (trans (+-comm (card (keep ms t)) (card (sdiff t s))) (cong (card (sdiff t s) +_) (card-same _ _ e f)))
  where
    ms : G.Row → Bool
    ms x = memb x s
    e : sub (keep ms t) (inter s t)
    e {x} m with ∈-keep⁻ ms t m
    ... | mt , p = ∈-keep⁺ (λ z → memb z t) s (memb-sound x s p) (memb-complete x t mt)
    f : sub (inter s t) (keep ms t)
    f {x} m with ∈-keep⁻ (λ z → memb z t) s m
    ... | ms′ , p = ∈-keep⁺ ms t (memb-sound x t p) (memb-complete x s ms′)

-- Fixture: three rows with one repeated count two, as the Lean Finset of the same rows.
card-fixture : card ((1 , []) ∷ (2 , 1 ∷ []) ∷ (1 , []) ∷ []) ≡ 2
card-fixture = refl

-- The account of a route on the work kept: the work it brings that was not kept, and the work it brings that was.
routeAccount : Route → List G.Row → Account
routeAccount r s = account (card (sdiff (added r) s)) (card (inter s (added r)))

-- A route's account is its cardinality identity: ΔF is the growth of the work kept and W_in the work it brings.
route-account-card : ∀ r s →
  card (apply r s) ≡ card s + deltaF (routeAccount r s) × workIn (routeAccount r s) ≡ card (added r)
route-account-card r s = card-app s (added r) , sym (card-sdiff-inter s (added r))

------------------------------------------------------------------------
-- The one inequality of a route step

-- The count as a rational, by the successor recursion.
toℚ : ℕ → ℚ
toℚ zero    = 0ℚ
toℚ (suc n) = 1ℚ +q toℚ n

toℚ-+ : ∀ m n → toℚ (m + n) ≡ toℚ m +q toℚ n
toℚ-+ zero    n = sym (ℚP.+-identityˡ (toℚ n))
toℚ-+ (suc m) n = trans (cong (1ℚ +q_) (toℚ-+ m n)) (sym (ℚP.+-assoc 1ℚ (toℚ m) (toℚ n)))

toℚ-nonNeg : ∀ n → 0ℚ ≤q toℚ n
toℚ-nonNeg zero    = ℚP.≤-refl
toℚ-nonNeg (suc n) = subst (_≤q 1ℚ +q toℚ n) (ℚP.+-identityˡ 0ℚ) (ℚP.+-mono-≤ (ℚP.nonNegative⁻¹ 1ℚ) (toℚ-nonNeg n))

-- A route's step of the one inequality at k_B T: ΔF the growth of the work kept, W_in the work brought, I = 0.
routeStep : ℚ → Route → List G.Row → O.Step
routeStep kT r s = record
  { kBT = kT ; deltaF = toℚ (card (apply r s)) -q toℚ (card s) ; wIn = toℚ (card (added r)) ; infoI = 0ℚ }

-- A route's step satisfies the one inequality ΔF ≤ W_in + k_B T·I at I = 0, with slack the work redone, and two route
-- steps at one k_B T chain by oneInequality-chain.
route-step-oneInequality : ∀ kT →
  (∀ r s → O.oneInequality (routeStep kT r s) ×
     O.Step.wIn (routeStep kT r s) -q O.Step.deltaF (routeStep kT r s) ≡ toℚ (dissipation (routeAccount r s))) ×
  (∀ r₁ r₂ s₁ s₂ → O.oneInequality (O.chain (routeStep kT r₁ s₁) (routeStep kT r₂ s₂)))
route-step-oneInequality kT = one , λ r₁ r₂ s₁ s₂ → O.oneInequality-chain (routeStep kT r₁ s₁) (routeStep kT r₂ s₂) refl (proj₁ (one r₁ s₁)) (proj₁ (one r₂ s₂))
  where
    open ℚS.+-*-Solver using (solve; _:+_; _:-_; _:*_; _:=_; con)
    one : ∀ r s → O.oneInequality (routeStep kT r s) ×
      O.Step.wIn (routeStep kT r s) -q O.Step.deltaF (routeStep kT r s) ≡ toℚ (dissipation (routeAccount r s))
    one r s = subst₂ _≤q_ (sym eqD) (sym eqW) ineq , slack
      where
        nk = newlyKept (routeAccount r s)
        rd = redone (routeAccount r s)
        cs = card s
        hk = proj₁ (route-account-card r s)
        hw = proj₂ (route-account-card r s)
        eqD : toℚ (card (apply r s)) -q toℚ cs ≡ toℚ nk
        eqD = trans (cong (λ z → toℚ z -q toℚ cs) hk)
                (trans (cong (_-q toℚ cs) (toℚ-+ cs nk)) (solve 2 (λ c n → (c :+ n) :- c := n) refl (toℚ cs) (toℚ nk)))
        eqA : toℚ (card (added r)) ≡ toℚ nk +q toℚ rd
        eqA = trans (cong toℚ (sym hw)) (toℚ-+ nk rd)
        eqW : toℚ (card (added r)) +q kT *q 0ℚ ≡ toℚ nk +q toℚ rd
        eqW = trans (solve 2 (λ w k → w :+ k :* con 0ℚ := w) refl (toℚ (card (added r))) kT) eqA
        ineq : toℚ nk ≤q toℚ nk +q toℚ rd
        ineq = subst (_≤q toℚ nk +q toℚ rd) (ℚP.+-identityʳ (toℚ nk)) (ℚP.+-monoʳ-≤ (toℚ nk) (toℚ-nonNeg rd))
        slack : toℚ (card (added r)) -q (toℚ (card (apply r s)) -q toℚ cs) ≡ toℚ rd
        slack = trans (cong₂ _-q_ eqA eqD) (solve 2 (λ n d → (n :+ d) :- n := d) refl (toℚ nk) (toℚ rd))

------------------------------------------------------------------------
-- HodgeRank on a curl-free family

plus-minus : ∀ a b → (a +ℤ b) -ℤ a ≡ b
plus-minus a b = begin
  (a +ℤ b) -ℤ a      ≡⟨ cong (_-ℤ a) (+ℤ-comm a b) ⟩
  (b +ℤ a) +ℤ (- a)  ≡⟨ +ℤ-assoc b a (- a) ⟩
  b +ℤ (a +ℤ (- a))  ≡⟨ cong (b +ℤ_) (+ℤ-inverseʳ a) ⟩
  b +ℤ 0ℤ            ≡⟨ +ℤ-identityʳ b ⟩
  b                  ∎
  where open ≡-Reasoning

-- Law 5: a comparison flow curl-free on every triangle is skew, equals the gradient of its potential from any base
-- attempt, and its potential orders attempts consistently with dominance (strictly along strict dominance).
hodge-gradient-consistent : (Y : Attempt → Attempt → ℤ) (o : Attempt) →
  (∀ i j k → Y i j +ℤ Y j k ≡ Y i k) →
  (∀ i → Y i i ≡ 0ℤ) × (∀ i j → Y i j +ℤ Y j i ≡ 0ℤ) × (∀ i j → Y i j ≡ Y o j -ℤ Y o i) ×
  ((∀ a b → Dominates b a → 0ℤ ≤ℤ Y a b) → ∀ a b → Dominates b a → Y o a ≤ℤ Y o b) ×
  ((∀ a b → Dominates b a → ¬ Dominates a b → 0ℤ <ℤ Y a b) →
     ∀ a b → Dominates b a → ¬ Dominates a b → Y o a <ℤ Y o b)
hodge-gradient-consistent Y o curl = h0 , skew , exact , mono , strict
  where
    h0 : ∀ i → Y i i ≡ 0ℤ
    h0 i = trans (sym (plus-minus (Y i i) (Y i i)))
                 (trans (cong (_-ℤ Y i i) (curl i i i)) (+ℤ-inverseʳ (Y i i)))

    skew : ∀ i j → Y i j +ℤ Y j i ≡ 0ℤ
    skew i j = trans (curl i j i) (h0 i)

    exact : ∀ i j → Y i j ≡ Y o j -ℤ Y o i
    exact i j = sym (trans (cong (_-ℤ Y o i) (sym (curl o i j))) (plus-minus (Y o i) (Y i j)))

    mono : (∀ a b → Dominates b a → 0ℤ ≤ℤ Y a b) → ∀ a b → Dominates b a → Y o a ≤ℤ Y o b
    mono hm a b d = subst₂ _≤ℤ_ (+ℤ-identityʳ (Y o a)) (curl o a b) (+-monoʳ-≤ (Y o a) (hm a b d))

    strict : (∀ a b → Dominates b a → ¬ Dominates a b → 0ℤ <ℤ Y a b) →
             ∀ a b → Dominates b a → ¬ Dominates a b → Y o a <ℤ Y o b
    strict hs a b d n = subst₂ _<ℤ_ (+ℤ-identityʳ (Y o a)) (curl o a b) (+-monoʳ-< (Y o a) (hs a b d n))

-- The flow of work kept, Y a b = |landed b| - |landed a|, is curl-free and non-negative along dominance, so Law 5
-- ranks attempts by it consistently with dominance.
workFlow-curl-free-and-monotone :
  (∀ i j k → ((Int.+ card (landed j)) -ℤ (Int.+ card (landed i))) +ℤ ((Int.+ card (landed k)) -ℤ (Int.+ card (landed j)))
               ≡ (Int.+ card (landed k)) -ℤ (Int.+ card (landed i))) ×
  (∀ a b → Dominates b a → 0ℤ ≤ℤ (Int.+ card (landed b)) -ℤ (Int.+ card (landed a)))
workFlow-curl-free-and-monotone =
  (λ i j k → solve 3 (λ x y z → (y :- x) :+ (z :- y) := z :- x) refl
                (Int.+ card (landed i)) (Int.+ card (landed j)) (Int.+ card (landed k))) ,
  (λ a b d → i≤j⇒0≤j-i (Int.+≤+ (card-sub (landed a) (landed b) (proj₂ (proj₂ d)))))
  where open ℤS.+-*-Solver using (solve; _:+_; _:-_; _:=_)
