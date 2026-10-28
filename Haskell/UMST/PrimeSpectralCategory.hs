-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# LANGUAGE CPP #-}
{-# LANGUAGE PackageImports #-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- Twin of Lean/PrimeSpectralCategory.lean, Coq/PrimeSpectralCategory.v and Agda/PrimeSpectralCategory.agda: the
-- guidance endofunctor acts on guided states by filtering the auxiliary channel and leaves the thermodynamic state
-- unchanged; it preserves identity and composition, the gate projection is natural for it, and the gate check, its
-- soundness and the admissibility it yields are invariant under it. Each theorem is a LiquidHaskell proof (checked
-- when the cabal library liquid-twins builds). The gate statements hold for every gate check and admissibility
-- relation (the gate of UMST.Concrete among them): the check and, for admissibility, its soundness are arguments,
-- where Lean uses gateCheck and gateCheckSound of Lean/Concrete/Gate.lean. The composite channel map is given with its
-- pointwise equation. A guided state is generic in its thermodynamic state (the theorems hold at every state type);
-- ConcreteGuidedState is the guided state over the gate state of UMST.Concrete, as in Lean.
module UMST.PrimeSpectralCategory
  ( GuidedState (..)
  , ConcreteGuidedState
  , gateProjection
  , applyChannelFilter
  , guidanceF_map
  , idChannel
  , guidanceF_id_map
  , guidanceF_map_comp
  , gate_projection_naturality
  , gateCheck_guidance_naturality
  , gateCheckSound_guidance
  , admissible_of_gateCheck_guidance
  ) where

#ifdef LIQUID_TWINS
import "umst-formal" PrimeSpectralGuidance (MultiplicativeChannel)
import "umst-formal" UMST.Concrete (ThermodynamicState)
#else
import PrimeSpectralGuidance (MultiplicativeChannel)
import UMST.Concrete (ThermodynamicState)
#endif

-- | A guided state: the thermodynamic state the gate reads and the auxiliary multiplicative channel.
{-@ data GuidedState st = GuidedState {thermo :: st, channel :: MultiplicativeChannel} @-}
data GuidedState st = GuidedState {thermo :: st, channel :: MultiplicativeChannel}

-- | The guided state over the gate state of UMST.Concrete.
type ConcreteGuidedState = GuidedState ThermodynamicState

-- | The gate projection: the auxiliary channel is invisible to the thermodynamic gate.
{-@ reflect gateProjection @-}
gateProjection :: GuidedState st -> st
gateProjection g = thermo g

-- | Apply a channel filter; the thermodynamic state is unchanged.
{-@ reflect applyChannelFilter @-}
applyChannelFilter :: GuidedState st -> (MultiplicativeChannel -> MultiplicativeChannel) -> GuidedState st
applyChannelFilter g f = GuidedState (thermo g) (f (channel g))

-- | The endofunctor's action on guided states.
{-@ reflect guidanceF_map @-}
guidanceF_map :: (MultiplicativeChannel -> MultiplicativeChannel) -> GuidedState st -> GuidedState st
guidanceF_map f g = applyChannelFilter g f

-- | The identity channel map.
{-@ reflect idChannel @-}
idChannel :: MultiplicativeChannel -> MultiplicativeChannel
idChannel c = c

{-@ guidanceF_id_map :: g:(GuidedState st) -> { guidanceF_map idChannel g == g } @-}
guidanceF_id_map :: GuidedState st -> ()
guidanceF_id_map (GuidedState _ c) = const () (idChannel c)

{-@ guidanceF_map_comp
      :: f:(MultiplicativeChannel -> MultiplicativeChannel) -> g:(MultiplicativeChannel -> MultiplicativeChannel)
      -> fg:(MultiplicativeChannel -> MultiplicativeChannel)
      -> (c:MultiplicativeChannel -> { fg c == f (g c) })
      -> s:(GuidedState st) -> { guidanceF_map fg s == guidanceF_map f (guidanceF_map g s) } @-}
guidanceF_map_comp
  :: (MultiplicativeChannel -> MultiplicativeChannel)
  -> (MultiplicativeChannel -> MultiplicativeChannel)
  -> (MultiplicativeChannel -> MultiplicativeChannel)
  -> (MultiplicativeChannel -> ())
  -> GuidedState st
  -> ()
guidanceF_map_comp _ _ _ pointwise (GuidedState _ c) = pointwise c

{-@ gate_projection_naturality
      :: f:(MultiplicativeChannel -> MultiplicativeChannel) -> g:(GuidedState st)
      -> { gateProjection (guidanceF_map f g) == gateProjection g } @-}
gate_projection_naturality :: (MultiplicativeChannel -> MultiplicativeChannel) -> GuidedState st -> ()
gate_projection_naturality _ (GuidedState _ _) = ()

{-@ gateCheck_guidance_naturality
      :: gateCheck:(st -> st -> Bool)
      -> f:(MultiplicativeChannel -> MultiplicativeChannel) -> g:(GuidedState st) -> t:(GuidedState st)
      -> { gateCheck (thermo (guidanceF_map f g)) (thermo (guidanceF_map f t)) == gateCheck (thermo g) (thermo t) } @-}
gateCheck_guidance_naturality
  :: (st -> st -> Bool)
  -> (MultiplicativeChannel -> MultiplicativeChannel)
  -> GuidedState st
  -> GuidedState st
  -> ()
gateCheck_guidance_naturality _ _ (GuidedState _ _) (GuidedState _ _) = ()

{-@ gateCheckSound_guidance
      :: gateCheck:(st -> st -> Bool)
      -> f:(MultiplicativeChannel -> MultiplicativeChannel) -> g:(GuidedState st) -> t:(GuidedState st)
      -> {_:() | gateCheck (thermo g) (thermo t) }
      -> { gateCheck (thermo (guidanceF_map f g)) (thermo (guidanceF_map f t)) } @-}
gateCheckSound_guidance
  :: (st -> st -> Bool)
  -> (MultiplicativeChannel -> MultiplicativeChannel)
  -> GuidedState st
  -> GuidedState st
  -> ()
  -> ()
gateCheckSound_guidance gateCheck f g t _ = gateCheck_guidance_naturality gateCheck f g t

{-@ admissible_of_gateCheck_guidance
      :: gateCheck:(st -> st -> Bool)
      -> admissible:(st -> st -> Bool)
      -> (o:st -> n:st -> {_:() | gateCheck o n } -> { admissible o n })
      -> f:(MultiplicativeChannel -> MultiplicativeChannel) -> g:(GuidedState st) -> t:(GuidedState st)
      -> {_:() | gateCheck (thermo g) (thermo t) }
      -> { admissible (thermo (guidanceF_map f g)) (thermo (guidanceF_map f t)) } @-}
admissible_of_gateCheck_guidance
  :: (st -> st -> Bool)
  -> (st -> st -> Bool)
  -> (st -> st -> () -> ())
  -> (MultiplicativeChannel -> MultiplicativeChannel)
  -> GuidedState st
  -> GuidedState st
  -> ()
  -> ()
admissible_of_gateCheck_guidance gateCheck _ gateCheckSound f g t h =
  gateCheckSound (thermo (guidanceF_map f g)) (thermo (guidanceF_map f t)) (gateCheckSound_guidance gateCheck f g t h)
