-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- Twin of Lean/Urge/OccupancyNotForge.lean, Coq/UrgeOccupancyNotForge.v and Agda/UrgeOccupancyNotForge.agda: the four
-- Urge names (occupancy, forge, meta, Padma) stay unfused: each carries its own string tag, the tags are pairwise
-- distinct, an attempted merge of two distinct names is a typed refusal and a held name an unfused verdict, and Padma
-- is the fourth name, not a fifth. Each theorem is a LiquidHaskell proof (checked when the cabal library liquid-twins
-- builds); Lean's natural numbers are Ints and Lean's fourNamesUnfused (a Prop) is its decided value.
module UMST.UrgeOccupancyNotForge
  ( OccupancyName (..)
  , ForgeName (..)
  , MetaName (..)
  , PadmaName (..)
  , UrgeUnfusedName (..)
  , FusionRefused (..)
  , OccupancyNotForgeVerdict (..)
  , OccupancyNotForgeConjunct (..)
  , urgeNameTag
  , urgeNameStringTag
  , fourNamesUnfused
  , classifyUrgeName
  , evaluateNameFusion
  , tryMerge
  , onfConjunctAdmits
  , onfFixtureConjunct
  , onfFixtureOccName
  , onfFixtureForgeName
  , onfFixtureMetaName
  , onfFixturePadmaName
  , occupancyNotForgeMarker
  , occupancy_string_tag
  , forge_string_tag
  , meta_string_tag
  , padma_string_tag
  , occupancy_tag_ne_forge
  , occupancy_tag_ne_meta
  , occupancy_tag_ne_padma
  , forge_tag_ne_meta
  , forge_tag_ne_padma
  , meta_tag_ne_padma
  , padma_tag_ne_occupancy
  , fourNamesUnfusedHolds
  , evaluate_name_fusion_refused_when_attempt
  , evaluate_name_fusion_ok_when_hold
  , try_merge_occupancy_forge_refused
  , try_merge_padma_occupancy_refused
  , onf_fixture_conjunct_admits
  , onf_fixture_four_tags_distinct
  , onf_fixture_occupancy_forge_merge_refused
  , onf_fixture_padma_occupancy_merge_refused
  , occupancy_not_forge_positive_refuse_not_silent
  , occupancyNotForgeMarkerNonempty
  , padma_not_fifth_urge_name
  ) where

{-@ data OccupancyName = OccupancyName {occSurrogate :: Int} @-}
data OccupancyName = OccupancyName {occSurrogate :: Int} deriving (Eq, Show)

{-@ data ForgeName = ForgeName {forgeSurrogate :: Int} @-}
data ForgeName = ForgeName {forgeSurrogate :: Int} deriving (Eq, Show)

{-@ data MetaName = MetaName {metaSurrogate :: Int} @-}
data MetaName = MetaName {metaSurrogate :: Int} deriving (Eq, Show)

{-@ data PadmaName = PadmaName {padmaSurrogate :: Int} @-}
data PadmaName = PadmaName {padmaSurrogate :: Int} deriving (Eq, Show)

data UrgeUnfusedName
  = Occupancy OccupancyName
  | Forge ForgeName
  | Meta MetaName
  | Padma PadmaName
  deriving (Eq, Show)

{-@ reflect urgeNameTag @-}
urgeNameTag :: UrgeUnfusedName -> Int
urgeNameTag (Occupancy _) = 0
urgeNameTag (Forge _) = 1
urgeNameTag (Meta _) = 2
urgeNameTag (Padma _) = 3

{-@ reflect urgeNameStringTag @-}
urgeNameStringTag :: UrgeUnfusedName -> String
urgeNameStringTag (Occupancy _) = "occupancy"
urgeNameStringTag (Forge _) = "forge"
urgeNameStringTag (Meta _) = "meta"
urgeNameStringTag (Padma _) = "padma"

{-@ occupancy_string_tag :: o:OccupancyName -> { urgeNameStringTag (Occupancy o) == "occupancy" } @-}
occupancy_string_tag :: OccupancyName -> ()
occupancy_string_tag _ = ()

{-@ forge_string_tag :: f:ForgeName -> { urgeNameStringTag (Forge f) == "forge" } @-}
forge_string_tag :: ForgeName -> ()
forge_string_tag _ = ()

{-@ meta_string_tag :: m:MetaName -> { urgeNameStringTag (Meta m) == "meta" } @-}
meta_string_tag :: MetaName -> ()
meta_string_tag _ = ()

{-@ padma_string_tag :: p:PadmaName -> { urgeNameStringTag (Padma p) == "padma" } @-}
padma_string_tag :: PadmaName -> ()
padma_string_tag _ = ()

{-@ occupancy_tag_ne_forge
      :: { urgeNameStringTag (Occupancy (OccupancyName 1)) /= urgeNameStringTag (Forge (ForgeName 2)) } @-}
occupancy_tag_ne_forge :: ()
occupancy_tag_ne_forge = ()

{-@ occupancy_tag_ne_meta
      :: { urgeNameStringTag (Occupancy (OccupancyName 1)) /= urgeNameStringTag (Meta (MetaName 3)) } @-}
occupancy_tag_ne_meta :: ()
occupancy_tag_ne_meta = ()

{-@ occupancy_tag_ne_padma
      :: { urgeNameStringTag (Occupancy (OccupancyName 1)) /= urgeNameStringTag (Padma (PadmaName 4)) } @-}
occupancy_tag_ne_padma :: ()
occupancy_tag_ne_padma = ()

{-@ forge_tag_ne_meta :: { urgeNameStringTag (Forge (ForgeName 2)) /= urgeNameStringTag (Meta (MetaName 3)) } @-}
forge_tag_ne_meta :: ()
forge_tag_ne_meta = ()

{-@ forge_tag_ne_padma :: { urgeNameStringTag (Forge (ForgeName 2)) /= urgeNameStringTag (Padma (PadmaName 4)) } @-}
forge_tag_ne_padma :: ()
forge_tag_ne_padma = ()

{-@ meta_tag_ne_padma :: { urgeNameStringTag (Meta (MetaName 3)) /= urgeNameStringTag (Padma (PadmaName 4)) } @-}
meta_tag_ne_padma :: ()
meta_tag_ne_padma = ()

{-@ padma_tag_ne_occupancy
      :: { urgeNameStringTag (Padma (PadmaName 4)) /= urgeNameStringTag (Occupancy (OccupancyName 1)) } @-}
padma_tag_ne_occupancy :: ()
padma_tag_ne_occupancy = ()

{-@ reflect fourNamesUnfused @-}
fourNamesUnfused :: Bool
fourNamesUnfused =
  urgeNameStringTag (Occupancy (OccupancyName 1)) /= urgeNameStringTag (Forge (ForgeName 2))
    && urgeNameStringTag (Forge (ForgeName 2)) /= urgeNameStringTag (Meta (MetaName 3))
    && urgeNameStringTag (Meta (MetaName 3)) /= urgeNameStringTag (Padma (PadmaName 4))
    && urgeNameStringTag (Padma (PadmaName 4)) /= urgeNameStringTag (Occupancy (OccupancyName 1))

{-@ fourNamesUnfusedHolds :: { fourNamesUnfused } @-}
fourNamesUnfusedHolds :: ()
fourNamesUnfusedHolds = ()

classifyUrgeName :: UrgeUnfusedName -> UrgeUnfusedName
classifyUrgeName n = n

data FusionRefused
  = OccupancyForge
  | OccupancyMeta
  | OccupancyPadma
  | ForgeMeta
  | ForgePadma
  | MetaPadma
  | SameDiscriminant
  deriving (Eq, Show)

data OccupancyNotForgeVerdict = UnfusedOk | FusionRefusedVerdict
  deriving (Eq, Show)

{-@ reflect evaluateNameFusion @-}
evaluateNameFusion :: Bool -> OccupancyNotForgeVerdict
evaluateNameFusion attemptMerge = if attemptMerge then FusionRefusedVerdict else UnfusedOk

{-@ evaluate_name_fusion_refused_when_attempt :: { evaluateNameFusion True == FusionRefusedVerdict } @-}
evaluate_name_fusion_refused_when_attempt :: ()
evaluate_name_fusion_refused_when_attempt = ()

{-@ evaluate_name_fusion_ok_when_hold :: { evaluateNameFusion False == UnfusedOk } @-}
evaluate_name_fusion_ok_when_hold :: ()
evaluate_name_fusion_ok_when_hold = ()

{-@ reflect tryMerge @-}
tryMerge :: UrgeUnfusedName -> UrgeUnfusedName -> FusionRefused
tryMerge (Occupancy _) (Forge _) = OccupancyForge
tryMerge (Forge _) (Occupancy _) = OccupancyForge
tryMerge (Occupancy _) (Meta _) = OccupancyMeta
tryMerge (Meta _) (Occupancy _) = OccupancyMeta
tryMerge (Occupancy _) (Padma _) = OccupancyPadma
tryMerge (Padma _) (Occupancy _) = OccupancyPadma
tryMerge (Forge _) (Meta _) = ForgeMeta
tryMerge (Meta _) (Forge _) = ForgeMeta
tryMerge (Forge _) (Padma _) = ForgePadma
tryMerge (Padma _) (Forge _) = ForgePadma
tryMerge (Meta _) (Padma _) = MetaPadma
tryMerge (Padma _) (Meta _) = MetaPadma
tryMerge _ _ = SameDiscriminant

{-@ try_merge_occupancy_forge_refused
      :: o:OccupancyName -> f:ForgeName -> { tryMerge (Occupancy o) (Forge f) == OccupancyForge } @-}
try_merge_occupancy_forge_refused :: OccupancyName -> ForgeName -> ()
try_merge_occupancy_forge_refused _ _ = ()

{-@ try_merge_padma_occupancy_refused
      :: p:PadmaName -> o:OccupancyName -> { tryMerge (Padma p) (Occupancy o) == OccupancyPadma } @-}
try_merge_padma_occupancy_refused :: PadmaName -> OccupancyName -> ()
try_merge_padma_occupancy_refused _ _ = ()

{-@ data OccupancyNotForgeConjunct = OccupancyNotForgeConjunct
      {fourNamesDistinct :: Bool, conjunctFusionRefused :: Bool, excitementPreserves :: Bool} @-}
data OccupancyNotForgeConjunct = OccupancyNotForgeConjunct
  {fourNamesDistinct :: Bool, conjunctFusionRefused :: Bool, excitementPreserves :: Bool}
  deriving (Eq, Show)

{-@ reflect onfConjunctAdmits @-}
onfConjunctAdmits :: OccupancyNotForgeConjunct -> Bool
onfConjunctAdmits c = fourNamesDistinct c && conjunctFusionRefused c && excitementPreserves c

{-@ reflect onfFixtureConjunct @-}
onfFixtureConjunct :: OccupancyNotForgeConjunct
onfFixtureConjunct = OccupancyNotForgeConjunct True True True

{-@ onf_fixture_conjunct_admits :: { onfConjunctAdmits onfFixtureConjunct } @-}
onf_fixture_conjunct_admits :: ()
onf_fixture_conjunct_admits = ()

{-@ reflect onfFixtureOccName @-}
onfFixtureOccName :: UrgeUnfusedName
onfFixtureOccName = Occupancy (OccupancyName 1)

{-@ reflect onfFixtureForgeName @-}
onfFixtureForgeName :: UrgeUnfusedName
onfFixtureForgeName = Forge (ForgeName 2)

{-@ reflect onfFixtureMetaName @-}
onfFixtureMetaName :: UrgeUnfusedName
onfFixtureMetaName = Meta (MetaName 3)

{-@ reflect onfFixturePadmaName @-}
onfFixturePadmaName :: UrgeUnfusedName
onfFixturePadmaName = Padma (PadmaName 4)

{-@ onf_fixture_four_tags_distinct
      :: { urgeNameTag onfFixtureOccName /= urgeNameTag onfFixtureForgeName
           && urgeNameTag onfFixtureForgeName /= urgeNameTag onfFixtureMetaName
           && urgeNameTag onfFixtureMetaName /= urgeNameTag onfFixturePadmaName
           && urgeNameTag onfFixturePadmaName /= urgeNameTag onfFixtureOccName } @-}
onf_fixture_four_tags_distinct :: ()
onf_fixture_four_tags_distinct = ()

{-@ onf_fixture_occupancy_forge_merge_refused :: { tryMerge onfFixtureOccName onfFixtureForgeName == OccupancyForge } @-}
onf_fixture_occupancy_forge_merge_refused :: ()
onf_fixture_occupancy_forge_merge_refused = ()

{-@ onf_fixture_padma_occupancy_merge_refused :: { tryMerge onfFixturePadmaName onfFixtureOccName == OccupancyPadma } @-}
onf_fixture_padma_occupancy_merge_refused :: ()
onf_fixture_padma_occupancy_merge_refused = ()

{-@ occupancy_not_forge_positive_refuse_not_silent :: { evaluateNameFusion True /= UnfusedOk } @-}
occupancy_not_forge_positive_refuse_not_silent :: ()
occupancy_not_forge_positive_refuse_not_silent = ()

-- | The marker string. Its length being positive (Lean) is its difference from the empty string, which the solver's
-- string theory reads from the literal.
{-@ reflect occupancyNotForgeMarker @-}
occupancyNotForgeMarker :: String
occupancyNotForgeMarker = "urge_int_occupancy_not_forge_v1"

{-@ occupancyNotForgeMarkerNonempty :: { occupancyNotForgeMarker /= "" } @-}
occupancyNotForgeMarkerNonempty :: ()
occupancyNotForgeMarkerNonempty = ()

{-@ padma_not_fifth_urge_name :: { urgeNameTag onfFixturePadmaName == 3 } @-}
padma_not_fifth_urge_name :: ()
padma_not_fifth_urge_name = ()
