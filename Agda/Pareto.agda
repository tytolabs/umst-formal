-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- Pareto (SEL-L2-PARETO-LEAN) — twin of Lean/Pareto.lean and
-- Coq/Pareto.v. Checked with --safe.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Pareto where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat as ℕ using (ℕ; zero; suc; s≤s)
open import Data.Nat.Properties as ℕP using (≤-refl; n≤1+n; ≤-trans; ≤-pred)
open import Data.Product using (_×_; _,_; proj₁; proj₂; ∃-syntax)
open import Data.Rational as ℚ using (ℚ; _≤_; _<_; _≤?_; _<?_)
open import Data.Rational.Properties as ℚP using (<-irrefl; ≤-trans; <-≤-trans; ≤-<-trans)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)
open import Relation.Nullary using (¬_; yes; no; Dec)

Obj2 : Set
Obj2 = ℚ × ℚ

ParetoDom : Obj2 → Obj2 → Set
ParetoDom a b =
  (proj₁ a ≤ proj₁ b) × (proj₂ a ≤ proj₂ b) × ((proj₁ a < proj₁ b) ⊎ (proj₂ a < proj₂ b))

paretoDom? : ∀ a b → Dec (ParetoDom a b)
paretoDom? (a1 , a2) (b1 , b2) with a1 ≤? b1 | a2 ≤? b2
... | no ¬p1 | _      = no (λ (p1 , _ , _) → ¬p1 p1)
... | yes _  | no ¬p2 = no (λ (_ , p2 , _) → ¬p2 p2)
... | yes p1 | yes p2 with a1 <? b1 | a2 <? b2
...   | yes q1 | _      = yes (p1 , p2 , inj₁ q1)
...   | no _   | yes q2 = yes (p1 , p2 , inj₂ q2)
...   | no ¬q1 | no ¬q2 = no (λ { (_ , _ , inj₁ q1) → ¬q1 q1
                                ; (_ , _ , inj₂ q2) → ¬q2 q2 })

paretoDomBool : Obj2 → Obj2 → Bool
paretoDomBool a b with paretoDom? a b
... | yes _ = true
... | no _  = false

anyDom? : (x : Obj2) → (xs : List Obj2) → Dec (∃[ y ] (y ∈ xs × ParetoDom y x))
anyDom? x [] = no (λ { (y , () , _) })
anyDom? x (a ∷ tl) with paretoDom? a x
... | yes h = yes (a , here refl , h)
... | no ¬h with anyDom? x tl
...   | yes (y , hy , hdom) = yes (y , there hy , hdom)
...   | no ¬tl = no (λ { (y , here refl , hd) → ¬h hd
                       ; (y , there hy , hd) → ¬tl (y , hy , hd) })

InFront : List Obj2 → Obj2 → Set
InFront xs x = (x ∈ xs) × (∀ y → y ∈ xs → ¬ ParetoDom y x)

paretoDom-irrefl-trans :
  (∀ a → ¬ ParetoDom a a) ×
  (∀ a b c → ParetoDom a b → ParetoDom b c → ParetoDom a c)
paretoDom-irrefl-trans =
  ( (λ { a (_ , _ , inj₁ h) → ℚP.<-irrefl refl h
       ; a (_ , _ , inj₂ h) → ℚP.<-irrefl refl h })
  , (λ { a b c (h1 , h2 , inj₁ h3) (g1 , g2 , _) →
           (ℚP.≤-trans h1 g1 , ℚP.≤-trans h2 g2 , inj₁ (ℚP.<-≤-trans h3 g1))
       ; a b c (h1 , h2 , inj₂ h3) (g1 , g2 , _) →
           (ℚP.≤-trans h1 g1 , ℚP.≤-trans h2 g2 , inj₂ (ℚP.<-≤-trans h3 g2)) })
  )

paretoFront-antichain :
  ∀ xs a b → InFront xs a → InFront xs b → ¬ ParetoDom a b
paretoFront-antichain xs a b (ha , _) (_ , hnb) = hnb a ha

private
  countDom : Obj2 → List Obj2 → ℕ
  countDom x [] = zero
  countDom x (a ∷ tl) with paretoDom? a x
  ... | yes _ = suc (countDom x tl)
  ... | no _  = countDom x tl

  countDom-mono :
    ∀ xs x y → ParetoDom y x → countDom y xs ℕ.≤ countDom x xs
  countDom-mono [] x y _ = ℕP.≤-refl
  countDom-mono (a ∷ tl) x y hyx with paretoDom? a y | paretoDom? a x
  ... | yes hay | yes _   = s≤s (countDom-mono tl x y hyx)
  ... | yes hay | no ¬hax = ⊥-elim (¬hax (proj₂ paretoDom-irrefl-trans a y x hay hyx))
  ... | no _    | yes _   = ℕP.≤-trans (countDom-mono tl x y hyx) (ℕP.n≤1+n _)
  ... | no _    | no _    = countDom-mono tl x y hyx

  countDom-strict :
    ∀ xs x y → y ∈ xs → ParetoDom y x → suc (countDom y xs) ℕ.≤ countDom x xs
  countDom-strict (a ∷ tl) x y (here refl) hyx with paretoDom? y y | paretoDom? y x
  ... | yes hyy | _       = ⊥-elim (proj₁ paretoDom-irrefl-trans y hyy)
  ... | no _    | yes _   = s≤s (countDom-mono tl x y hyx)
  ... | no _    | no ¬hyx = ⊥-elim (¬hyx hyx)
  countDom-strict (a ∷ tl) x y (there htl) hyx with paretoDom? a y | paretoDom? a x
  ... | yes hay | yes _   = s≤s (countDom-strict tl x y htl hyx)
  ... | yes hay | no ¬hax = ⊥-elim (¬hax (proj₂ paretoDom-irrefl-trans a y x hay hyx))
  ... | no _    | yes _   = ℕP.≤-trans (countDom-strict tl x y htl hyx) (ℕP.n≤1+n _)
  ... | no _    | no _    = countDom-strict tl x y htl hyx

  complete-aux :
    ∀ k xs x → x ∈ xs → countDom x xs ℕ.≤ k →
    InFront xs x ⊎ ∃[ y ] (InFront xs y × ParetoDom y x)
  complete-aux zero xs x hx hle with anyDom? x xs
  ... | no ¬dom = inj₁ (hx , λ y hy hd → ¬dom (y , hy , hd))
  ... | yes (y , hy , hyx) with ℕP.≤-trans (countDom-strict xs x y hy hyx) hle
  ...   | ()
  complete-aux (suc k') xs x hx hle with anyDom? x xs
  ... | no ¬dom = inj₁ (hx , λ y hy hd → ¬dom (y , hy , hd))
  ... | yes (y , hy , hyx) with complete-aux k' xs y hy (≤-pred (ℕP.≤-trans (countDom-strict xs x y hy hyx) hle))
  ...   | inj₁ hyF = inj₂ (y , hyF , hyx)
  ...   | inj₂ (z , hzF , hzy) = inj₂ (z , hzF , proj₂ paretoDom-irrefl-trans z y x hzy hyx)

paretoFront-complete :
  ∀ xs x → x ∈ xs → InFront xs x ⊎ ∃[ y ] (InFront xs y × ParetoDom y x)
paretoFront-complete xs x hx = complete-aux (countDom x xs) xs x hx ℕP.≤-refl

paretoFront-perm :
  ∀ xs ys → (∀ z → (z ∈ xs → z ∈ ys) × (z ∈ ys → z ∈ xs)) →
  ∀ x → (InFront xs x → InFront ys x) × (InFront ys x → InFront xs x)
paretoFront-perm xs ys hEq x =
  ( (λ (hx , hnd) → (proj₁ (hEq x) hx , λ y hy → hnd y (proj₂ (hEq y) hy)))
  , (λ (hx , hnd) → (proj₂ (hEq x) hx , λ y hy → hnd y (proj₁ (hEq y) hy)))
  )

LexLe : Obj2 → Obj2 → Set
LexLe a b = (proj₁ a < proj₁ b) ⊎ ((proj₁ a ≡ proj₁ b) × (proj₂ a ≤ proj₂ b))

lexWinner-mem-paretoFront :
  ∀ xs w → w ∈ xs → (∀ y → y ∈ xs → LexLe w y) → InFront xs w
lexWinner-mem-paretoFront xs w hw hMin =
  (hw , λ y hy (hy1 , hy2 , hst) → helper (hMin y hy) hy1 hy2 hst)
  where
    helper : ∀ {a b} → LexLe a b → proj₁ b ≤ proj₁ a → proj₂ b ≤ proj₂ a →
             ((proj₁ b < proj₁ a) ⊎ (proj₂ b < proj₂ a)) → ⊥
    helper (inj₁ hlt) hy1 _ _ = ℚP.<-irrefl refl (ℚP.<-≤-trans hlt hy1)
    helper (inj₂ (heq , _)) _ _ (inj₁ h1) = ℚP.<-irrefl (sym heq) h1
    helper (inj₂ (_ , hle)) _ _ (inj₂ h2) = ℚP.<-irrefl refl (ℚP.≤-<-trans hle h2)
