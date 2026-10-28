-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- |
-- The thin category WebMat and the gate natural transformation GateNT; twin of Lean/Web/WebMat.lean,
-- Coq/Web/WebMat.v and Agda/Web/WebMat.agda. An arrow is built only by the smart constructor 'mkHom', which refuses a
-- target the gate does not admit; arrows between two objects are equal (the category is thin), so the category and
-- functor laws hold by construction. Each Lean theorem has a QuickCheck property @prop_*@, run by
-- @test/WebProps.hs@; a property tests the statement on samples and proves nothing.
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

import Data.Maybe (isJust)
import UMST.Web

-- | An arrow of WebMat at tolerance @eps@: its endpoints, the target admitted by the gate.
data Hom = Hom {homTolerance :: Rational, homSource :: WebStateTensor, homTarget :: WebStateTensor}
  deriving (Eq, Show)

mkHom :: Rational -> WebStateTensor -> WebStateTensor -> Maybe Hom
mkHom eps s t = if isAdmissible t eps then Just (Hom eps s t) else Nothing

idHom :: Rational -> WebStateTensor -> Maybe Hom
idHom eps s = mkHom eps s s

compHom :: Hom -> Hom -> Maybe Hom
compHom f g
  | homTarget f == homSource g && homTolerance f == homTolerance g = Just (Hom (homTolerance f) (homSource f) (homTarget g))
  | otherwise = Nothing

proposalPreserves :: Rational -> (WebStateTensor -> WebStateTensor) -> [WebStateTensor] -> Bool
proposalPreserves eps propose = all (\s -> not (isAdmissible s eps) || isAdmissible (propose s) eps)

mapObj :: (WebStateTensor -> WebStateTensor) -> WebStateTensor -> WebStateTensor
mapObj propose = propose

mapHom :: (WebStateTensor -> WebStateTensor) -> Hom -> Maybe Hom
mapHom propose f = mkHom (homTolerance f) (propose (homSource f)) (propose (homTarget f))

classify :: Rational -> (WebStateTensor -> WebStateTensor) -> WebStateTensor -> Maybe WebStateTensor
classify = makeWebGateArrow

gateNT :: Rational -> (WebStateTensor -> WebStateTensor) -> WebStateTensor -> Maybe WebStateTensor
gateNT = classify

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
prop_webmat_gateNT_some_iff eps d s = isJust (gateNT eps (shift d) s) == isAdmissible (shift d s) eps

prop_webmat_gateNT_wellTyped :: Rational -> Rational -> WebStateTensor -> Bool
prop_webmat_gateNT_wellTyped eps d s = webWellTyped eps (makeWebGateArrow eps (shift d)) [s]

prop_webmat_gateNT_natural_step :: Rational -> WebStateTensor -> WebStateTensor -> Bool
prop_webmat_gateNT_natural_step eps s t = case mkHom eps s t of
  Just _ -> isAdmissible (id t) eps && gateNT eps id t == Just t
  Nothing -> True

prop_webmat_gateNT_natural :: Rational -> WebStateTensor -> WebStateTensor -> Bool
prop_webmat_gateNT_natural eps s t = (isJust (mkHom eps s t)) `implies` (gateNT eps id t == Just t)

prop_webmat_gateNT_on_mapObj :: Rational -> Rational -> WebStateTensor -> Bool
prop_webmat_gateNT_on_mapObj eps d t = gateNT eps (shift d) (mapObj (shift d) t) == makeWebGateArrow eps (shift d) (shift d t)

prop_webmat_neutral_idHom :: Bool
prop_webmat_neutral_idHom = isJust (idHom defaultIntTolerance neutral)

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
