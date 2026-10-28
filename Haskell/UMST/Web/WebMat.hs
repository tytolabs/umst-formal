-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- The thin category WebMat and the gate natural transformation GateNT; twin of Lean/Web/WebMat.lean,
-- Coq/Web/WebMat.v and Agda/Web/WebMat.agda. An arrow is built only by the smart constructor 'mkHom', which refuses a
-- target the gate does not admit; arrows between two objects are equal (the category is thin), so the category and
-- functor laws hold by construction. The target's admission is a refinement of the record field (Lean's gate_ok), so
-- LiquidHaskell refuses any construction of an arrow whose target the gate does not admit. Each Lean theorem has a
-- LiquidHaskell proof (its refinement signature states the theorem over these definitions; checked when the cabal
-- library liquid-twins builds) and a QuickCheck property @prop_*@, run by @test/WebProps.hs@, which tests the
-- statement on samples and proves nothing.
module UMST.Web.WebMat
  ( Hom
  , homSource
  , homTarget
  , mkHom
  , idHom
  , compHom
  , proposalPreserves
  , mapObj
  , mapHom
  , classify
  , gateNT
  , idObj
  , constObj
  , composeObj
  , isSome
  , compAfter
  , compBefore
  , mapMaybeHom
  , compBoth
  , idHom_of_admissible
  , hom_id_comp
  , hom_comp_id
  , hom_comp_assoc
  , proposal_map_id
  , proposal_map_comp
  , proposal_mapObj_comp
  , gateNT_def
  , gateNT_eq_makeWebGateArrow
  , gateNT_some_iff
  , gateNT_wellTyped
  , gateNT_natural_step
  , gateNT_natural
  , gateNT_on_mapObj
  , neutral_idHom
  , gateNT_rejects_heavy
  , proposalPreserves_id
  , gateNT_accepts_neutral_id
  , proposal_gate_functoriality_neutral_gate
  , proposal_gate_functoriality_neutral_map
  , proposalPreserves_const
  , prop_webmat_hom_id_comp
  , prop_webmat_hom_comp_id
  , prop_webmat_hom_comp_assoc
  , prop_webmat_proposal_map_id
  , prop_webmat_proposal_map_comp
  , prop_webmat_proposal_mapObj_comp
  , prop_webmat_gateNT_def
  , prop_webmat_gateNT_eq_makeWebGateArrow
  , prop_webmat_gateNT_some_iff
  , prop_webmat_gateNT_wellTyped
  , prop_webmat_gateNT_natural_step
  , prop_webmat_gateNT_natural
  , prop_webmat_gateNT_on_mapObj
  , prop_webmat_neutral_idHom
  , prop_webmat_gateNT_rejects_heavy
  , prop_webmat_ProposalPreserves_id
  , prop_webmat_gateNT_accepts_neutral_id
  , prop_webmat_proposal_gate_functoriality_neutral_gate
  , prop_webmat_proposal_gate_functoriality_neutral_map
  , prop_webmat_ProposalPreserves_const
  ) where

import UMST.Web

-- | An arrow of WebMat at tolerance @eps@: its endpoints, the target admitted by the gate.
{-@ data Hom = Hom
      { homTolerance :: Rational
      , homSource :: WebStateTensor
      , homTarget :: {t:WebStateTensor | isAdmissible t homTolerance}
      } @-}
data Hom = Hom {homTolerance :: Rational, homSource :: WebStateTensor, homTarget :: WebStateTensor}
  deriving (Eq, Show)

{-@ reflect mkHom @-}
mkHom :: Rational -> WebStateTensor -> WebStateTensor -> Maybe Hom
mkHom eps s t = if isAdmissible t eps then Just (Hom eps s t) else Nothing

{-@ reflect idHom @-}
idHom :: Rational -> WebStateTensor -> Maybe Hom
idHom eps s = mkHom eps s s

{-@ reflect compHom @-}
compHom :: Hom -> Hom -> Maybe Hom
compHom f g =
  if homTarget f == homSource g && homTolerance f == homTolerance g
    then Just (Hom (homTolerance f) (homSource f) (homTarget g))
    else Nothing

proposalPreserves :: Rational -> (WebStateTensor -> WebStateTensor) -> [WebStateTensor] -> Bool
proposalPreserves eps propose = all (\s -> not (isAdmissible s eps) || isAdmissible (propose s) eps)

{-@ reflect mapObj @-}
mapObj :: (WebStateTensor -> WebStateTensor) -> WebStateTensor -> WebStateTensor
mapObj propose s = propose s

{-@ reflect mapHom @-}
mapHom :: (WebStateTensor -> WebStateTensor) -> Hom -> Maybe Hom
mapHom propose f = mkHom (homTolerance f) (propose (homSource f)) (propose (homTarget f))

{-@ reflect classify @-}
classify :: Rational -> (WebStateTensor -> WebStateTensor) -> WebStateTensor -> Maybe WebStateTensor
classify eps propose s = makeWebGateArrow eps propose s

{-@ reflect gateNT @-}
gateNT :: Rational -> (WebStateTensor -> WebStateTensor) -> WebStateTensor -> Maybe WebStateTensor
gateNT eps propose s = classify eps propose s

-- | Whether an optional value is present (Data.Maybe.isJust, written here because the solver cannot sort that one).
present :: Maybe a -> Bool
present Nothing = False
present (Just _) = True

implies :: Bool -> Bool -> Bool
implies a b = not a || b

-- | Shift every scalar leg by @d@: a proposal map with which the properties exercise non-identity functors.
shift :: Rational -> WebStateTensor -> WebStateTensor
shift d s = s {intentFidelity = intentFidelity s + d}

prop_webmat_hom_id_comp :: Rational -> WebStateTensor -> WebStateTensor -> Bool
prop_webmat_hom_id_comp eps s t = case (idHom eps s, mkHom eps s t) of
  (Just i, Just f) -> compHom i f == Just f
  _ -> True

prop_webmat_hom_comp_id :: Rational -> WebStateTensor -> WebStateTensor -> Bool
prop_webmat_hom_comp_id eps s t = case (mkHom eps s t, idHom eps t) of
  (Just f, Just i) -> compHom f i == Just f
  _ -> True

prop_webmat_hom_comp_assoc :: Rational -> WebStateTensor -> WebStateTensor -> WebStateTensor -> WebStateTensor -> Bool
prop_webmat_hom_comp_assoc eps a b c d = case (mkHom eps a b, mkHom eps b c, mkHom eps c d) of
  (Just f, Just g, Just h) -> (compHom f g >>= (`compHom` h)) == (compHom g h >>= compHom f)
  _ -> True

prop_webmat_proposal_map_id :: Rational -> Rational -> WebStateTensor -> Bool
prop_webmat_proposal_map_id eps d s = case idHom eps s of
  Just i | isAdmissible (shift d s) eps -> mapHom (shift d) i == idHom eps (shift d s)
  _ -> True

prop_webmat_proposal_map_comp :: Rational -> Rational -> WebStateTensor -> WebStateTensor -> WebStateTensor -> Bool
prop_webmat_proposal_map_comp eps d a b c = case (mkHom eps a b, mkHom eps b c) of
  (Just f, Just g)
    | all (\x -> isAdmissible (shift d x) eps) [b, c] ->
        (compHom f g >>= mapHom (shift d)) == (do f' <- mapHom (shift d) f; g' <- mapHom (shift d) g; compHom f' g')
  _ -> True

prop_webmat_proposal_mapObj_comp :: Rational -> Rational -> WebStateTensor -> Bool
prop_webmat_proposal_mapObj_comp d e s = mapObj (shift d . shift e) s == mapObj (shift d) (mapObj (shift e) s)

prop_webmat_gateNT_def :: Rational -> Rational -> WebStateTensor -> Bool
prop_webmat_gateNT_def eps d s =
  gateNT eps (shift d) s == (let s' = shift d s in if webGateCheck s' eps then Just s' else Nothing)

prop_webmat_gateNT_eq_makeWebGateArrow :: Rational -> Rational -> WebStateTensor -> Bool
prop_webmat_gateNT_eq_makeWebGateArrow eps d s = gateNT eps (shift d) s == makeWebGateArrow eps (shift d) s

prop_webmat_gateNT_some_iff :: Rational -> Rational -> WebStateTensor -> Bool
prop_webmat_gateNT_some_iff eps d s = present (gateNT eps (shift d) s) == isAdmissible (shift d s) eps

prop_webmat_gateNT_wellTyped :: Rational -> Rational -> WebStateTensor -> Bool
prop_webmat_gateNT_wellTyped eps d s = webWellTyped eps (makeWebGateArrow eps (shift d)) [s]

prop_webmat_gateNT_natural_step :: Rational -> WebStateTensor -> WebStateTensor -> Bool
prop_webmat_gateNT_natural_step eps s t = case mkHom eps s t of
  Just _ -> isAdmissible (id t) eps && gateNT eps id t == Just t
  Nothing -> True

prop_webmat_gateNT_natural :: Rational -> WebStateTensor -> WebStateTensor -> Bool
prop_webmat_gateNT_natural eps s t = (present (mkHom eps s t)) `implies` (gateNT eps id t == Just t)

prop_webmat_gateNT_on_mapObj :: Rational -> Rational -> WebStateTensor -> Bool
prop_webmat_gateNT_on_mapObj eps d t = gateNT eps (shift d) (mapObj (shift d) t) == makeWebGateArrow eps (shift d) (shift d t)

prop_webmat_neutral_idHom :: Bool
prop_webmat_neutral_idHom = present (idHom defaultIntTolerance neutral)

prop_webmat_gateNT_rejects_heavy :: Bool
prop_webmat_gateNT_rejects_heavy = gateNT defaultIntTolerance (const heavyPresentation) neutral == Nothing

prop_webmat_ProposalPreserves_id :: Rational -> WebStateTensor -> Bool
prop_webmat_ProposalPreserves_id eps s = proposalPreserves eps id [s]

prop_webmat_gateNT_accepts_neutral_id :: Bool
prop_webmat_gateNT_accepts_neutral_id = gateNT defaultIntTolerance id neutral == Just neutral

prop_webmat_proposal_gate_functoriality_neutral_gate :: Bool
prop_webmat_proposal_gate_functoriality_neutral_gate = gateNT defaultIntTolerance id neutral == Just neutral

prop_webmat_proposal_gate_functoriality_neutral_map :: Bool
prop_webmat_proposal_gate_functoriality_neutral_map =
  (idHom defaultIntTolerance neutral >>= mapHom id) == idHom defaultIntTolerance neutral

prop_webmat_ProposalPreserves_const :: Rational -> WebStateTensor -> WebStateTensor -> Bool
prop_webmat_ProposalPreserves_const eps t s = isAdmissible t eps `implies` proposalPreserves eps (const t) [s]

-- ---------------------------------------------------------------------------------------------------------------
-- The proofs. Each term below proves the Lean theorem of the same name over the definitions above; a hypothesis is
-- an argument whose refinement is the assumed proposition, and Lean's ProposalPreserves ε p is the function type
-- x:Obj -> {isAdmissible x ε} -> {isAdmissible (p x) ε}.
-- ---------------------------------------------------------------------------------------------------------------

-- | The identity proposal (Lean id).
{-@ reflect idObj @-}
idObj :: WebStateTensor -> WebStateTensor
idObj s = s

-- | The constant proposal to @t@ (Lean fun _ => t).
{-@ reflect constObj @-}
constObj :: WebStateTensor -> WebStateTensor -> WebStateTensor
constObj t _ = t

-- | The composite proposal (Lean propose ∘ g).
{-@ reflect composeObj @-}
composeObj :: (WebStateTensor -> WebStateTensor) -> (WebStateTensor -> WebStateTensor) -> WebStateTensor -> WebStateTensor
composeObj p g s = p (g s)

{-@ reflect isSome @-}
isSome :: Maybe WebStateTensor -> Bool
isSome Nothing = False
isSome (Just _) = True

-- | (f ∘ g) ∘ h, composed where defined.
{-@ reflect compAfter @-}
compAfter :: Maybe Hom -> Hom -> Maybe Hom
compAfter Nothing _ = Nothing
compAfter (Just fg) h = compHom fg h

-- | f ∘ (g ∘ h), composed where defined.
{-@ reflect compBefore @-}
compBefore :: Hom -> Maybe Hom -> Maybe Hom
compBefore _ Nothing = Nothing
compBefore f (Just gh) = compHom f gh

{-@ reflect mapMaybeHom @-}
mapMaybeHom :: (WebStateTensor -> WebStateTensor) -> Maybe Hom -> Maybe Hom
mapMaybeHom _ Nothing = Nothing
mapMaybeHom p (Just f) = mapHom p f

{-@ reflect compBoth @-}
compBoth :: Maybe Hom -> Maybe Hom -> Maybe Hom
compBoth (Just f) (Just g) = compHom f g
compBoth _ _ = Nothing

{-@ hom_id_comp
      :: f:Hom -> {_:() | isAdmissible (homSource f) (homTolerance f) }
      -> { idHom (homTolerance f) (homSource f) == Just (Hom (homTolerance f) (homSource f) (homSource f))
           && compHom (Hom (homTolerance f) (homSource f) (homSource f)) f == Just f } @-}
hom_id_comp :: Hom -> Proof -> Proof
hom_id_comp (Hom _ _ _) _ = ()

{-@ hom_comp_id
      :: f:Hom
      -> { idHom (homTolerance f) (homTarget f) == Just (Hom (homTolerance f) (homTarget f) (homTarget f))
           && compHom f (Hom (homTolerance f) (homTarget f) (homTarget f)) == Just f } @-}
hom_comp_id :: Hom -> Proof
hom_comp_id (Hom _ _ _) = ()

{-@ hom_comp_assoc :: f:Hom -> g:Hom -> h:Hom -> { compAfter (compHom f g) h == compBefore f (compHom g h) } @-}
hom_comp_assoc :: Hom -> Hom -> Hom -> Proof
hom_comp_assoc (Hom e _ t) (Hom e' s' u) (Hom e'' s'' _) =
  if t == s' && e == e' then (if u == s'' && e' == e'' then () else ()) else (if u == s'' && e' == e'' then () else ())

{-@ proposal_map_id
      :: eps:Rational -> propose:(WebStateTensor -> WebStateTensor)
      -> (x:WebStateTensor -> {_:() | isAdmissible x eps } -> { isAdmissible (propose x) eps })
      -> s:WebStateTensor -> {_:() | isAdmissible s eps }
      -> { mapHom propose (Hom eps s s) == idHom eps (propose s)
           && idHom eps (propose s) == Just (Hom eps (propose s) (propose s)) } @-}
proposal_map_id
  :: Rational -> (WebStateTensor -> WebStateTensor) -> (WebStateTensor -> Proof -> Proof) -> WebStateTensor -> Proof -> Proof
proposal_map_id _ _ h s _ = h s ()

{-@ proposal_map_comp
      :: propose:(WebStateTensor -> WebStateTensor) -> f:Hom -> g:Hom
      -> {_:() | homTarget f == homSource g && homTolerance f == homTolerance g }
      -> (x:WebStateTensor -> {_:() | isAdmissible x (homTolerance f) } -> { isAdmissible (propose x) (homTolerance f) })
      -> { mapMaybeHom propose (compHom f g) == compBoth (mapHom propose f) (mapHom propose g) } @-}
proposal_map_comp
  :: (WebStateTensor -> WebStateTensor) -> Hom -> Hom -> Proof -> (WebStateTensor -> Proof -> Proof) -> Proof
proposal_map_comp _ (Hom _ _ t) (Hom _ _ u) _ h = h t () &&& h u ()

{-@ proposal_mapObj_comp
      :: propose:(WebStateTensor -> WebStateTensor) -> g:(WebStateTensor -> WebStateTensor) -> s:WebStateTensor
      -> { composeObj propose g s == mapObj propose (mapObj g s) } @-}
proposal_mapObj_comp :: (WebStateTensor -> WebStateTensor) -> (WebStateTensor -> WebStateTensor) -> WebStateTensor -> Proof
proposal_mapObj_comp _ _ _ = ()

{-@ gateNT_def
      :: eps:Rational -> propose:(WebStateTensor -> WebStateTensor) -> s:WebStateTensor
      -> { (webGateCheck (propose s) eps => gateNT eps propose s == Just (propose s))
           && (not (webGateCheck (propose s) eps) => gateNT eps propose s == Nothing) } @-}
gateNT_def :: Rational -> (WebStateTensor -> WebStateTensor) -> WebStateTensor -> Proof
gateNT_def _ _ _ = ()

{-@ gateNT_eq_makeWebGateArrow
      :: eps:Rational -> propose:(WebStateTensor -> WebStateTensor) -> s:WebStateTensor
      -> { gateNT eps propose s == makeWebGateArrow eps propose s } @-}
gateNT_eq_makeWebGateArrow :: Rational -> (WebStateTensor -> WebStateTensor) -> WebStateTensor -> Proof
gateNT_eq_makeWebGateArrow _ _ _ = ()

{-@ gateNT_some_iff
      :: eps:Rational -> propose:(WebStateTensor -> WebStateTensor) -> s:WebStateTensor
      -> { isSome (gateNT eps propose s) <=> isAdmissible (propose s) eps } @-}
gateNT_some_iff :: Rational -> (WebStateTensor -> WebStateTensor) -> WebStateTensor -> Proof
gateNT_some_iff _ _ _ = ()

{-@ gateNT_wellTyped
      :: eps:Rational -> propose:(WebStateTensor -> WebStateTensor) -> s:WebStateTensor -> s':WebStateTensor
      -> {_:() | makeWebGateArrow eps propose s == Just s' } -> { isAdmissible s' eps } @-}
gateNT_wellTyped :: Rational -> (WebStateTensor -> WebStateTensor) -> WebStateTensor -> WebStateTensor -> Proof -> Proof
gateNT_wellTyped eps propose s s' h = makeWebGateArrowWellTyped eps propose s s' h

{-@ gateNT_natural_step
      :: propose:(WebStateTensor -> WebStateTensor) -> f:Hom
      -> (x:WebStateTensor -> {_:() | isAdmissible x (homTolerance f) } -> { isAdmissible (propose x) (homTolerance f) })
      -> { isAdmissible (propose (homTarget f)) (homTolerance f)
           && gateNT (homTolerance f) propose (homTarget f) == Just (propose (homTarget f)) } @-}
gateNT_natural_step :: (WebStateTensor -> WebStateTensor) -> Hom -> (WebStateTensor -> Proof -> Proof) -> Proof
gateNT_natural_step _ (Hom _ _ t) h = h t ()

{-@ gateNT_natural
      :: propose:(WebStateTensor -> WebStateTensor) -> f:Hom
      -> (x:WebStateTensor -> {_:() | isAdmissible x (homTolerance f) } -> { isAdmissible (propose x) (homTolerance f) })
      -> { gateNT (homTolerance f) propose (homTarget f) == Just (propose (homTarget f)) } @-}
gateNT_natural :: (WebStateTensor -> WebStateTensor) -> Hom -> (WebStateTensor -> Proof -> Proof) -> Proof
gateNT_natural propose f h = gateNT_natural_step propose f h

{-@ gateNT_on_mapObj
      :: eps:Rational -> propose:(WebStateTensor -> WebStateTensor) -> t:WebStateTensor
      -> { gateNT eps propose (mapObj propose t) == makeWebGateArrow eps propose (propose t) } @-}
gateNT_on_mapObj :: Rational -> (WebStateTensor -> WebStateTensor) -> WebStateTensor -> Proof
gateNT_on_mapObj _ _ _ = ()

{-@ neutral_idHom
      :: { idHom defaultIntTolerance neutral == Just (Hom defaultIntTolerance neutral neutral) } @-}
neutral_idHom :: Proof
neutral_idHom = idHom_of_admissible defaultIntTolerance neutral neutral_admissible

-- | The identity arrow exists at an admitted object (used by the fixture proofs).
{-@ idHom_of_admissible
      :: eps:Rational -> s:WebStateTensor -> {_:() | isAdmissible s eps }
      -> { idHom eps s == Just (Hom eps s s) && mkHom eps s s == Just (Hom eps s s) } @-}
idHom_of_admissible :: Rational -> WebStateTensor -> Proof -> Proof
idHom_of_admissible _ _ _ = ()

{-@ gateNT_rejects_heavy
      :: propose:(WebStateTensor -> WebStateTensor) -> {_:() | propose neutral == heavyPresentation }
      -> { gateNT defaultIntTolerance propose neutral == Nothing } @-}
gateNT_rejects_heavy :: (WebStateTensor -> WebStateTensor) -> Proof -> Proof
gateNT_rejects_heavy propose _ =
  heavy_inadmissible &&& gateNT_def defaultIntTolerance propose neutral &&& webGateCheck_true_iff (propose neutral) defaultIntTolerance

{-@ proposalPreserves_id
      :: eps:Rational -> x:WebStateTensor -> {_:() | isAdmissible x eps } -> { isAdmissible (idObj x) eps } @-}
proposalPreserves_id :: Rational -> WebStateTensor -> Proof -> Proof
proposalPreserves_id _ _ _ = ()

{-@ gateNT_accepts_neutral_id
      :: s:WebStateTensor -> {_:() | s == neutral } -> { gateNT defaultIntTolerance idObj s == Just neutral } @-}
gateNT_accepts_neutral_id :: WebStateTensor -> Proof -> Proof
gateNT_accepts_neutral_id s _ =
  neutral_admissible &&& gateNT_def defaultIntTolerance idObj s &&& webGateCheck_true_iff (idObj s) defaultIntTolerance

{-@ proposal_gate_functoriality_neutral_gate :: { gateNT defaultIntTolerance idObj neutral == Just neutral } @-}
proposal_gate_functoriality_neutral_gate :: Proof
proposal_gate_functoriality_neutral_gate = gateNT_accepts_neutral_id neutral ()

{-@ proposal_gate_functoriality_neutral_map
      :: { mapHom idObj (Hom defaultIntTolerance neutral neutral) == idHom defaultIntTolerance neutral } @-}
proposal_gate_functoriality_neutral_map :: Proof
proposal_gate_functoriality_neutral_map =
  idHom_of_admissible defaultIntTolerance neutral neutral_admissible &&& const () (idObj neutral)

{-@ proposalPreserves_const
      :: eps:Rational -> t:WebStateTensor -> {_:() | isAdmissible t eps }
      -> x:WebStateTensor -> {_:() | isAdmissible x eps } -> { isAdmissible (constObj t x) eps } @-}
proposalPreserves_const :: Rational -> WebStateTensor -> Proof -> WebStateTensor -> Proof -> Proof
proposalPreserves_const _ _ _ _ _ = ()
