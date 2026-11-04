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
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module WorkKept where

open import Data.Integer using (ℤ; 0ℤ; -_) renaming (_+_ to _+ℤ_; _-_ to _-ℤ_; _≤_ to _≤ℤ_; _<_ to _<ℤ_)
open import Data.Integer.Properties using (+-monoʳ-≤; +-monoʳ-<)
  renaming (+-comm to +ℤ-comm; +-assoc to +ℤ-assoc; +-identityʳ to +ℤ-identityʳ; +-inverseʳ to +ℤ-inverseʳ)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; _++_; foldl)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.Nat using (ℕ; _+_; _≤_; _≤?_; _≟_)
open import Data.Nat.Properties using (≰⇒≥; m≤m+n; ≤-trans; +-assoc; +-comm)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂; [_,_]′)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst₂; module ≡-Reasoning)
open import Relation.Nullary using (¬_; yes; no)

open import EvidenceFormMeet using (EvidenceForm; rank; meet; meet-idempotent; meet-commutative; meet-associative)
import GSetFold as G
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
