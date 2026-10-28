-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- Twin of Lean/Urge/OccupancyNotForge.lean: the four Urge names (occupancy, forge, meta, Padma) stay unfused: each
-- carries its own string tag, the tags are pairwise distinct (decided string equality), an attempted merge of two
-- distinct names is a typed refusal and a held name an unfused verdict, and Padma is the fourth name, not a fifth.
-- No postulate.

module UrgeOccupancyNotForge where

open import Data.Bool using (Bool; true; false; _∧_; if_then_else_)
open import Data.Nat using (ℕ; zero; suc; _>_; s≤s; z≤n)
open import Data.Product using (_×_; _,_)
open import Data.String using (String; length)
open import Data.String.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Relation.Nullary.Decidable using (from-no)

record OccupancyName : Set where
  constructor mkOccupancyName
  field occSurrogate : ℕ

record ForgeName : Set where
  constructor mkForgeName
  field forgeSurrogate : ℕ

record MetaName : Set where
  constructor mkMetaName
  field metaSurrogate : ℕ

record PadmaName : Set where
  constructor mkPadmaName
  field padmaSurrogate : ℕ

data UrgeUnfusedName : Set where
  occupancy : OccupancyName → UrgeUnfusedName
  forge     : ForgeName → UrgeUnfusedName
  meta      : MetaName → UrgeUnfusedName
  padma     : PadmaName → UrgeUnfusedName

urgeNameTag : UrgeUnfusedName → ℕ
urgeNameTag (occupancy _) = 0
urgeNameTag (forge _)     = 1
urgeNameTag (meta _)      = 2
urgeNameTag (padma _)     = 3

urgeNameStringTag : UrgeUnfusedName → String
urgeNameStringTag (occupancy _) = "occupancy"
urgeNameStringTag (forge _)     = "forge"
urgeNameStringTag (meta _)      = "meta"
urgeNameStringTag (padma _)     = "padma"

occupancy-string-tag : (o : OccupancyName) → urgeNameStringTag (occupancy o) ≡ "occupancy"
occupancy-string-tag o = refl

forge-string-tag : (f : ForgeName) → urgeNameStringTag (forge f) ≡ "forge"
forge-string-tag f = refl

meta-string-tag : (m : MetaName) → urgeNameStringTag (meta m) ≡ "meta"
meta-string-tag m = refl

padma-string-tag : (p : PadmaName) → urgeNameStringTag (padma p) ≡ "padma"
padma-string-tag p = refl

occupancy-tag-ne-forge : urgeNameStringTag (occupancy (mkOccupancyName 1)) ≢ urgeNameStringTag (forge (mkForgeName 2))
occupancy-tag-ne-forge = from-no ("occupancy" ≟ "forge")

occupancy-tag-ne-meta : urgeNameStringTag (occupancy (mkOccupancyName 1)) ≢ urgeNameStringTag (meta (mkMetaName 3))
occupancy-tag-ne-meta = from-no ("occupancy" ≟ "meta")

occupancy-tag-ne-padma : urgeNameStringTag (occupancy (mkOccupancyName 1)) ≢ urgeNameStringTag (padma (mkPadmaName 4))
occupancy-tag-ne-padma = from-no ("occupancy" ≟ "padma")

forge-tag-ne-meta : urgeNameStringTag (forge (mkForgeName 2)) ≢ urgeNameStringTag (meta (mkMetaName 3))
forge-tag-ne-meta = from-no ("forge" ≟ "meta")

forge-tag-ne-padma : urgeNameStringTag (forge (mkForgeName 2)) ≢ urgeNameStringTag (padma (mkPadmaName 4))
forge-tag-ne-padma = from-no ("forge" ≟ "padma")

meta-tag-ne-padma : urgeNameStringTag (meta (mkMetaName 3)) ≢ urgeNameStringTag (padma (mkPadmaName 4))
meta-tag-ne-padma = from-no ("meta" ≟ "padma")

padma-tag-ne-occupancy : urgeNameStringTag (padma (mkPadmaName 4)) ≢ urgeNameStringTag (occupancy (mkOccupancyName 1))
padma-tag-ne-occupancy = from-no ("padma" ≟ "occupancy")

fourNamesUnfused : Set
fourNamesUnfused =
  (urgeNameStringTag (occupancy (mkOccupancyName 1)) ≢ urgeNameStringTag (forge (mkForgeName 2))) ×
  (urgeNameStringTag (forge (mkForgeName 2)) ≢ urgeNameStringTag (meta (mkMetaName 3))) ×
  (urgeNameStringTag (meta (mkMetaName 3)) ≢ urgeNameStringTag (padma (mkPadmaName 4))) ×
  (urgeNameStringTag (padma (mkPadmaName 4)) ≢ urgeNameStringTag (occupancy (mkOccupancyName 1)))

fourNamesUnfusedHolds : fourNamesUnfused
fourNamesUnfusedHolds = occupancy-tag-ne-forge , forge-tag-ne-meta , meta-tag-ne-padma , padma-tag-ne-occupancy

classifyUrgeName : UrgeUnfusedName → UrgeUnfusedName
classifyUrgeName n = n

data FusionRefused : Set where
  occupancyForge occupancyMeta occupancyPadma forgeMeta forgePadma metaPadma sameDiscriminant : FusionRefused

data OccupancyNotForgeVerdict : Set where
  unfusedOk fusionRefused : OccupancyNotForgeVerdict

evaluateNameFusion : Bool → OccupancyNotForgeVerdict
evaluateNameFusion attemptMerge = if attemptMerge then fusionRefused else unfusedOk

evaluate-name-fusion-refused-when-attempt : evaluateNameFusion true ≡ fusionRefused
evaluate-name-fusion-refused-when-attempt = refl

evaluate-name-fusion-ok-when-hold : evaluateNameFusion false ≡ unfusedOk
evaluate-name-fusion-ok-when-hold = refl

tryMerge : UrgeUnfusedName → UrgeUnfusedName → FusionRefused
tryMerge (occupancy _) (forge _)     = occupancyForge
tryMerge (forge _)     (occupancy _) = occupancyForge
tryMerge (occupancy _) (meta _)      = occupancyMeta
tryMerge (meta _)      (occupancy _) = occupancyMeta
tryMerge (occupancy _) (padma _)     = occupancyPadma
tryMerge (padma _)     (occupancy _) = occupancyPadma
tryMerge (forge _)     (meta _)      = forgeMeta
tryMerge (meta _)      (forge _)     = forgeMeta
tryMerge (forge _)     (padma _)     = forgePadma
tryMerge (padma _)     (forge _)     = forgePadma
tryMerge (meta _)      (padma _)     = metaPadma
tryMerge (padma _)     (meta _)      = metaPadma
tryMerge _             _             = sameDiscriminant

try-merge-occupancy-forge-refused : (o : OccupancyName) (f : ForgeName) → tryMerge (occupancy o) (forge f) ≡ occupancyForge
try-merge-occupancy-forge-refused o f = refl

try-merge-padma-occupancy-refused : (p : PadmaName) (o : OccupancyName) → tryMerge (padma p) (occupancy o) ≡ occupancyPadma
try-merge-padma-occupancy-refused p o = refl

record OccupancyNotForgeConjunct : Set where
  constructor mkOnfConjunct
  field
    fourNamesDistinct     : Bool
    conjunctFusionRefused : Bool
    excitementPreserves   : Bool
open OccupancyNotForgeConjunct

onfConjunctAdmits : OccupancyNotForgeConjunct → Bool
onfConjunctAdmits c = fourNamesDistinct c ∧ conjunctFusionRefused c ∧ excitementPreserves c

onfFixtureConjunct : OccupancyNotForgeConjunct
onfFixtureConjunct = mkOnfConjunct true true true

onf-fixture-conjunct-admits : onfConjunctAdmits onfFixtureConjunct ≡ true
onf-fixture-conjunct-admits = refl

onfFixtureOccName onfFixtureForgeName onfFixtureMetaName onfFixturePadmaName : UrgeUnfusedName
onfFixtureOccName   = occupancy (mkOccupancyName 1)
onfFixtureForgeName = forge (mkForgeName 2)
onfFixtureMetaName  = meta (mkMetaName 3)
onfFixturePadmaName = padma (mkPadmaName 4)

onf-fixture-four-tags-distinct :
  (urgeNameTag onfFixtureOccName ≢ urgeNameTag onfFixtureForgeName) ×
  (urgeNameTag onfFixtureForgeName ≢ urgeNameTag onfFixtureMetaName) ×
  (urgeNameTag onfFixtureMetaName ≢ urgeNameTag onfFixturePadmaName) ×
  (urgeNameTag onfFixturePadmaName ≢ urgeNameTag onfFixtureOccName)
onf-fixture-four-tags-distinct = (λ ()) , (λ ()) , (λ ()) , (λ ())

onf-fixture-occupancy-forge-merge-refused : tryMerge onfFixtureOccName onfFixtureForgeName ≡ occupancyForge
onf-fixture-occupancy-forge-merge-refused = refl

onf-fixture-padma-occupancy-merge-refused : tryMerge onfFixturePadmaName onfFixtureOccName ≡ occupancyPadma
onf-fixture-padma-occupancy-merge-refused = refl

occupancy-not-forge-positive-refuse-not-silent : evaluateNameFusion true ≢ unfusedOk
occupancy-not-forge-positive-refuse-not-silent ()

occupancyNotForgeMarker : String
occupancyNotForgeMarker = "urge_int_occupancy_not_forge_v1"

occupancyNotForgeMarkerNonempty : length occupancyNotForgeMarker > 0
occupancyNotForgeMarkerNonempty = s≤s z≤n

padma-not-fifth-urge-name : urgeNameTag onfFixturePadmaName ≡ 3
padma-not-fifth-urge-name = refl
