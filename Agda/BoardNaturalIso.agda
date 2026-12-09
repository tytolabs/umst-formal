-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- BoardNaturalIso (FORMAL-BOARD-NATURAL-ISO):
-- Exact Agda twin of Lean/BoardNaturalIso.lean, Coq/BoardNaturalIso.v,
-- and Haskell/UMST/BoardNaturalIso.hs.
-- Checked with --safe.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module BoardNaturalIso where

open import Data.List using (List; []; _∷_; map)
open import Data.Product using (_×_; _,_; Σ; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)

record SchemaInstance (K A : Set) : Set where
  constructor mkSchemaInstance
  field
    entries : List (K × A)

open SchemaInstance public

mapEntries : ∀ {K A B : Set} → (A → B) → SchemaInstance K A → SchemaInstance K B
mapEntries f s = mkSchemaInstance (map (λ p → proj₁ p , f (proj₂ p)) (entries s))

record BoardView (K A : Set) : Set where
  constructor mkBoardView
  field
    bvState : SchemaInstance K A

record DevView (K A : Set) : Set where
  constructor mkDevView
  field
    dvState : SchemaInstance K A

open BoardView public
open DevView public

toBoard : ∀ {K A : Set} → DevView K A → BoardView K A
toBoard d = mkBoardView (dvState d)

toDev : ∀ {K A : Set} → BoardView K A → DevView K A
toDev b = mkDevView (bvState b)

mapBoard : ∀ {K A B : Set} → (A → B) → BoardView K A → BoardView K B
mapBoard f b = mkBoardView (mapEntries f (bvState b))

mapDev : ∀ {K A B : Set} → (A → B) → DevView K A → DevView K B
mapDev f d = mkDevView (mapEntries f (dvState d))

-- 1. `board_natural_iso.natural_iso`
natural-iso :
  ∀ {K A B : Set} (f : A → B) →
  (∀ (d : DevView K A) → toDev (toBoard d) ≡ d) ×
  (∀ (b : BoardView K A) → toBoard (toDev b) ≡ b) ×
  (∀ (d : DevView K A) → toBoard (mapDev f d) ≡ mapBoard f (toBoard d))
natural-iso f = (λ _ → refl) , (λ _ → refl) , (λ _ → refl)

-- `latest` projects a history list onto its last element, if any.
latest : ∀ {A : Set} → List A → List A
latest []           = []
latest (x ∷ [])     = x ∷ []
latest (_ ∷ y ∷ ys) = latest (y ∷ ys)

-- 2. `board_natural_iso.latest_is_projection`
latest-is-projection : ∀ {A : Set} (h : List A) → latest (latest h) ≡ latest h
latest-is-projection []           = refl
latest-is-projection (x ∷ [])     = refl
latest-is-projection (_ ∷ y ∷ ys) = latest-is-projection (y ∷ ys)

-- Encoding with a left inverse on a keyed record set.
record LeftInvEncoding (A B : Set) : Set where
  constructor mkLeftInvEncoding
  field
    encode  : A → B
    decode  : B → A
    leftInv : ∀ x → decode (encode x) ≡ x

open LeftInvEncoding public

-- 3. `board_natural_iso.decode_encode_id`
decode-encode-id : ∀ {A B : Set} (E : LeftInvEncoding A B) (x : A) → decode E (encode E x) ≡ x
decode-encode-id E x = leftInv E x

-- 4. `board_natural_iso.encode_decode_on_image`
encode-decode-on-image :
  ∀ {A B : Set} (E : LeftInvEncoding A B) (y : B) →
  Σ A (λ x → encode E x ≡ y) → encode E (decode E y) ≡ y
encode-decode-on-image E _ (x , refl) = cong (encode E) (leftInv E x)

inducedEdge : ∀ {A B : Set} → LeftInvEncoding A B → (A → A) → B → B
inducedEdge E edgeA b = encode E (edgeA (decode E b))

-- 5. `board_natural_iso.edge_map_commutes`
edge-map-commutes :
  ∀ {A B : Set} (E : LeftInvEncoding A B) (edgeA : A → A) (x : A) →
  inducedEdge E edgeA (encode E x) ≡ encode E (edgeA x)
edge-map-commutes E edgeA x = cong (λ v → encode E (edgeA v)) (leftInv E x)
