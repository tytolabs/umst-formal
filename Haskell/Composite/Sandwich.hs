-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}
-- |
-- The stiffnesses of a sandwich panel on exact rationals; twin of Lean/Composite/Sandwich.lean,
-- Coq/Composite/Sandwich.v and Agda/Composite/Sandwich.agda. test/SandwichProps.hs decides the statements on random
-- panels: the face integral and the shear energy equivalent are Definitions (no SecondLaw case in their statements),
-- the signs of D and S and the convexity of the elastic energy are Bounds by SecondLaw. Each statement is also a
-- LiquidHaskell proof (checked when the cabal library liquid-twins builds): face_integral and shear_energy_equivalent
-- are the two Definitions, and passive_bounds is the Bound by SecondLaw over the exact transition case of
-- "UMST.CoreAdmissibleQ" (the passive route proved there).
module Composite.Sandwich
  ( antiderivSq
  , bendingRigidity
  , shearStiffness
  , psi
  , ratS
  , face_integral
  , shear_energy_equivalent
  , passive_bounds
  , pbZero
  , pbConvex
  , pbSigns
  , pbForward
  , pbBackward
  ) where

import Data.Ratio (Ratio)
import UMST.CoreAdmissibleQ (QState (..), coreAdmissibleQ, massDensityQ, admissible_relaxation_nonnegQ, ratQ_zero, relaxation_secondLawQ_iff, relaxedStateQ)

{-@ embed Ratio * as real @-}

-- PLE unfolds the reflected definitions only in the proofs that read them.
{-@ ple ratS_zero @-}
{-@ ple ratS_one @-}
{-@ ple ratS_two @-}
{-@ ple face_integral @-}
{-@ ple shear_energy_equivalent @-}
{-@ ple psiGap @-}
{-@ ple psiNonNeg @-}
{-@ ple chordGapNonNeg @-}
{-@ ple signsNonNeg @-}
{-@ ple pbZero @-}
{-@ ple psiExpand @-}

-- | The rational of an integer literal (a literal of type Rational is not read by the solver; see "UMST.CoreAdmissibleQ").
{-@ reflect ratS @-}
ratS :: Int -> Ratio Integer
ratS n = fromIntegral n

-- | The value of the literal zero.
{-@ ratS_zero :: { ratS 0 == 0 } @-}
ratS_zero :: ()
ratS_zero = ()

{-@ ratS_one :: { ratS 1 == 1 } @-}
ratS_one :: ()
ratS_one = ()

{-@ ratS_two :: { ratS 2 == 2 } @-}
ratS_two :: ()
ratS_two = ()

-- | The antiderivative z^3 / 3 of z^2.
{-@ reflect antiderivSq @-}
antiderivSq :: Rational -> Rational
antiderivSq z = z * z * z / ratS 3

-- | Bending rigidity per unit width of two faces of thickness @t@ and modulus @e@ at distance @d@ between centres.
{-@ reflect bendingRigidity @-}
bendingRigidity :: Rational -> Rational -> Rational -> Rational
bendingRigidity e t d = e * t * (d * d) / ratS 2 + e * (t * t * t) / ratS 6

-- | Shear stiffness per unit width of a core of thickness @tc@ and shear modulus @g@ between faces @d@ apart.
{-@ reflect shearStiffness @-}
{-@ shearStiffness :: Rational -> Rational -> tc:{Rational | tc /= 0} -> Rational @-}
shearStiffness :: Rational -> Rational -> Rational -> Rational
shearStiffness g d tc = g * (d * d) / tc

-- | The elastic energy of curvature @k@ and shear strain @gam@: 1/2 D k^2 + 1/2 S gam^2.
{-@ reflect psi @-}
psi :: Rational -> Rational -> Rational -> Rational -> Rational
psi dd ss k gam = ratS 1 / ratS 2 * dd * (k * k) + ratS 1 / ratS 2 * ss * (gam * gam)

-- | Face integral (sandwich.face_integral): twice the antiderivative difference over the face is D.
{-@ face_integral :: e:Rational -> t:Rational -> d:Rational
      -> { ratS 2 * e * (antiderivSq (d / ratS 2 + t / ratS 2) - antiderivSq (d / ratS 2 - t / ratS 2)) == bendingRigidity e t d } @-}
face_integral :: Rational -> Rational -> Rational -> ()
face_integral _ _ _ = ()

-- | Shear energy equivalence (sandwich.shear_energy_equivalent): the core energy at the stress Q/d is Q^2/(2S).
{-@ shear_energy_equivalent :: g:{Rational | g /= 0} -> d:{Rational | d /= 0} -> tc:{Rational | tc /= 0} -> q:Rational
      -> { (q / d) * (q / d) * tc / (ratS 2 * g) == (q * q) / (ratS 2 * shearStiffness g d tc) } @-}
shear_energy_equivalent :: Rational -> Rational -> Rational -> Rational -> ()
shear_energy_equivalent _ _ _ _ = ()

{-@ sqNonNeg :: x:Rational -> { x * x >= 0 } @-}
sqNonNeg :: Rational -> ()
sqNonNeg _ = ()

{-@ mulNonNeg :: a:{Rational | a >= 0} -> b:{Rational | b >= 0} -> { a * b >= 0 } @-}
mulNonNeg :: Rational -> Rational -> ()
mulNonNeg _ _ = ()

-- | The convexity gap of psi: l psi(x) + (1 - l) psi(y) - psi(l x + (1 - l) y) = l (1 - l) / 2 (D dk^2 + S dg^2).
{-@ psiGap :: dd:Rational -> ss:Rational -> l:Rational -> k1:Rational -> g1:Rational -> k2:Rational -> g2:Rational
      -> { l * psi dd ss k1 g1 + (ratS 1 - l) * psi dd ss k2 g2
           - psi dd ss (l * k1 + (ratS 1 - l) * k2) (l * g1 + (ratS 1 - l) * g2)
           == l * (ratS 1 - l) / ratS 2 * (dd * ((k1 - k2) * (k1 - k2)) + ss * ((g1 - g2) * (g1 - g2))) } @-}
psiGap :: Rational -> Rational -> Rational -> Rational -> Rational -> Rational -> Rational -> ()
psiGap _ _ _ _ _ _ _ = ()

{-@ psiNonNeg :: dd:{Rational | dd >= 0} -> ss:{Rational | ss >= 0} -> k:Rational -> g:Rational -> { psi dd ss k g >= 0 } @-}
psiNonNeg :: Rational -> Rational -> Rational -> Rational -> ()
psiNonNeg dd ss k g = case sqNonNeg k of
  () -> case sqNonNeg g of
    () -> case mulNonNeg dd (k * k) of
      () -> case mulNonNeg ss (g * g) of
        () -> ()

{-@ chordGapNonNeg :: dd:{Rational | dd >= 0} -> ss:{Rational | ss >= 0} -> l:{Rational | l >= 0 && l <= 1}
      -> k1:Rational -> g1:Rational -> k2:Rational -> g2:Rational
      -> { l * (ratS 1 - l) / ratS 2 * (dd * ((k1 - k2) * (k1 - k2)) + ss * ((g1 - g2) * (g1 - g2))) >= 0 } @-}
chordGapNonNeg :: Rational -> Rational -> Rational -> Rational -> Rational -> Rational -> Rational -> ()
chordGapNonNeg dd ss l k1 g1 k2 g2 = case sqNonNeg (k1 - k2) of
  () -> case sqNonNeg (g1 - g2) of
    () -> case mulNonNeg dd ((k1 - k2) * (k1 - k2)) of
      () -> case mulNonNeg ss ((g1 - g2) * (g1 - g2)) of
        () -> case mulNonNeg l (ratS 1 - l) of
          () -> case mulNonNeg (l * (ratS 1 - l)) (dd * ((k1 - k2) * (k1 - k2)) + ss * ((g1 - g2) * (g1 - g2))) of
            () -> ()

{-@ signsNonNeg :: e:{Rational | e >= 0} -> gm:{Rational | gm >= 0} -> t:{Rational | t >= 0} -> d:Rational
      -> tc:{Rational | tc > 0} -> { bendingRigidity e t d >= 0 && shearStiffness gm d tc >= 0 } @-}
signsNonNeg :: Rational -> Rational -> Rational -> Rational -> Rational -> ()
signsNonNeg e gm t d tc = case sqNonNeg d of
  () -> case sqNonNeg t of
    () -> case mulNonNeg e t of
      () -> case mulNonNeg (e * t) (d * d) of
        () -> case mulNonNeg (t * t) t of
          () -> case mulNonNeg e (t * t * t) of
            () -> case mulNonNeg gm (d * d) of
              () -> case shearOverPos (gm * (d * d)) tc of
                () -> ()

-- | A non-negative numerator over a positive denominator is non-negative.
{-@ shearOverPos :: n:{Rational | n >= 0} -> tc:{Rational | tc > 0} -> { n / tc >= 0 } @-}
shearOverPos :: Rational -> Rational -> ()
shearOverPos _ _ = ()


-- | psi vanishes at the natural state.
{-@ pbZero :: dd:Rational -> ss:Rational -> { psi dd ss 0 0 == 0 } @-}
pbZero :: Rational -> Rational -> ()
pbZero _ _ = case ratS_zero of () -> ()

-- | For D, S >= 0 and 0 <= l <= 1, psi lies below its chords.
{-@ pbConvex :: dd:{Rational | dd >= 0} -> ss:{Rational | ss >= 0} -> l:{Rational | l >= 0 && l <= 1}
      -> k1:Rational -> g1:Rational -> k2:Rational -> g2:Rational
      -> { psi dd ss (l * k1 + (ratS 1 - l) * k2) (l * g1 + (ratS 1 - l) * g2)
           <= l * psi dd ss k1 g1 + (ratS 1 - l) * psi dd ss k2 g2 } @-}
pbConvex :: Rational -> Rational -> Rational -> Rational -> Rational -> Rational -> Rational -> ()
pbConvex dd ss l k1 g1 k2 g2 = case psiGap dd ss l k1 g1 k2 g2 of
  () -> chordGapNonNeg dd ss l k1 g1 k2 g2

-- | For E, G, t >= 0 and tc > 0 the rigidity D and the stiffness S are non-negative.
{-@ pbSigns :: e:{Rational | e >= 0} -> gm:{Rational | gm >= 0} -> t:{Rational | t >= 0} -> d:Rational
      -> tc:{Rational | tc > 0} -> { bendingRigidity e t d >= 0 && shearStiffness gm d tc >= 0 } @-}
pbSigns :: Rational -> Rational -> Rational -> Rational -> Rational -> ()
pbSigns = signsNonNeg

-- | Inside the mass ball, the relaxation of psi to the natural state is admissible when D, S >= 0.
{-@ pbForward :: rho:Rational -> rho':Rational -> dd:{Rational | dd >= 0} -> ss:{Rational | ss >= 0}
      -> k:Rational -> g:Rational -> { massDensityQ (QState rho (psi dd ss k g)) (relaxedStateQ rho')
                                       => coreAdmissibleQ (QState rho (psi dd ss k g)) (relaxedStateQ rho') } @-}
pbForward :: Rational -> Rational -> Rational -> Rational -> Rational -> Rational -> ()
pbForward rho rho' dd ss k g = keepImp
  (massDensityQ (QState rho (psi dd ss k g)) (relaxedStateQ rho'))
  (coreAdmissibleQ (QState rho (psi dd ss k g)) (relaxedStateQ rho'))
  (case psiNonNeg dd ss k g of
    () -> case ratQ_zero of
      () -> relaxation_secondLawQ_iff rho rho' (psi dd ss k g))

-- | An implication proof, passed through with its two sides named.
{-@ keepImp :: a:Bool -> b:Bool -> {v:() | a => b} -> {v:() | a => b} @-}
keepImp :: Bool -> Bool -> () -> ()
keepImp _ _ x = x

-- | The defining equation of psi at any state, one unfolding.
{-@ psiExpand :: dd:Rational -> ss:Rational -> k:Rational -> g:Rational
      -> { psi dd ss k g == ratS 1 / ratS 2 * dd * (k * k) + ratS 1 / ratS 2 * ss * (g * g) } @-}
psiExpand :: Rational -> Rational -> Rational -> Rational -> ()
psiExpand _ _ _ _ = ()

-- | One half, from the facts about the literals.
{-@ halfIsHalf :: { ratS 2 * (ratS 1 / ratS 2) == 1 } @-}
halfIsHalf :: ()
halfIsHalf = case ratS_one of () -> case ratS_two of () -> ()

-- | Twice the energy at the curvature 1 is D.
{-@ psiCurvK :: dd:Rational -> ss:Rational -> { ratS 2 * psi dd ss (ratS 1) (ratS 0) == dd } @-}
psiCurvK :: Rational -> Rational -> ()
psiCurvK dd ss = case psiExpand dd ss (ratS 1) (ratS 0) of
  () -> case halfIsHalf of
    () -> case ratS_one of
      () -> case ratS_zero of () -> ()

-- | Twice the energy at the shear strain 1 is S.
{-@ psiCurvG :: dd:Rational -> ss:Rational -> { ratS 2 * psi dd ss (ratS 0) (ratS 1) == ss } @-}
psiCurvG :: Rational -> Rational -> ()
psiCurvG dd ss = case psiExpand dd ss (ratS 0) (ratS 1) of
  () -> case halfIsHalf of
    () -> case ratS_one of
      () -> case ratS_zero of () -> ()

-- | An admissible relaxation from the curvature 1 gives D >= 0.
{-@ pbBackK :: rho:Rational -> rho':Rational -> dd:Rational -> ss:Rational
      -> { coreAdmissibleQ (QState rho (psi dd ss (ratS 1) (ratS 0))) (relaxedStateQ rho') => dd >= 0 } @-}
pbBackK :: Rational -> Rational -> Rational -> Rational -> ()
pbBackK rho rho' dd ss = case psiCurvK dd ss of
  () -> case admissible_relaxation_nonnegQ rho rho' (psi dd ss (ratS 1) (ratS 0)) of
    () -> case ratQ_zero of () -> ()

-- | An admissible relaxation from the shear strain 1 gives S >= 0.
{-@ pbBackG :: rho:Rational -> rho':Rational -> dd:Rational -> ss:Rational
      -> { coreAdmissibleQ (QState rho (psi dd ss (ratS 0) (ratS 1))) (relaxedStateQ rho') => ss >= 0 } @-}
pbBackG :: Rational -> Rational -> Rational -> Rational -> ()
pbBackG rho rho' dd ss = case psiCurvG dd ss of
  () -> case admissible_relaxation_nonnegQ rho rho' (psi dd ss (ratS 0) (ratS 1)) of
    () -> case ratQ_zero of () -> ()

-- | A panel whose energy relaxes admissibly from the curvature 1 and from the shear strain 1 has D, S >= 0.
{-@ pbBackward :: rho:Rational -> rho':Rational -> dd:Rational -> ss:Rational
      -> { (coreAdmissibleQ (QState rho (psi dd ss (ratS 1) (ratS 0))) (relaxedStateQ rho')
            && coreAdmissibleQ (QState rho (psi dd ss (ratS 0) (ratS 1))) (relaxedStateQ rho'))
           => (dd >= 0 && ss >= 0) } @-}
pbBackward :: Rational -> Rational -> Rational -> Rational -> ()
pbBackward rho rho' dd ss = andImp
  (coreAdmissibleQ (QState rho (psi dd ss (ratS 1) (ratS 0))) (relaxedStateQ rho'))
  (coreAdmissibleQ (QState rho (psi dd ss (ratS 0) (ratS 1))) (relaxedStateQ rho'))
  (dd >= 0) (ss >= 0)
  (pbBackK rho rho' dd ss) (pbBackG rho rho' dd ss)

-- | Propositional step of pbBackward: two implications give the implication between the conjunctions.
{-@ andImp :: a:Bool -> b:Bool -> p:Bool -> q:Bool -> {v:() | a => p} -> {v:() | b => q} -> {v:() | (a && b) => (p && q)} @-}
andImp :: Bool -> Bool -> Bool -> Bool -> () -> () -> ()
andImp _ _ _ _ _ _ = ()

-- | Passive bounds (sandwich.passive_bounds), the Bound by SecondLaw through the passive route over the exact
-- transition case of "UMST.CoreAdmissibleQ", as the five proofs the Lean, Coq and Agda row theorem conjoins:
-- psi vanishes at the natural state; psi lies below its chords; the rigidity and the stiffness are non-negative;
-- inside the mass ball the relaxation is admissible; and an admissible relaxation from the curvature 1 and from the
-- shear strain 1 (the two instances the proof of twoMode_stiffness_nonneg uses) gives D, S >= 0.
{-@ passive_bounds :: ( da:Rational -> sa:Rational -> { psi da sa 0 0 == 0 }
      , db:{Rational | db >= 0} -> sb:{Rational | sb >= 0} -> lb:{Rational | lb >= 0 && lb <= 1}
          -> k1b:Rational -> g1b:Rational -> k2b:Rational -> g2b:Rational
          -> { psi db sb (lb * k1b + (ratS 1 - lb) * k2b) (lb * g1b + (ratS 1 - lb) * g2b)
               <= lb * psi db sb k1b g1b + (ratS 1 - lb) * psi db sb k2b g2b }
      , ec:{Rational | ec >= 0} -> gc:{Rational | gc >= 0} -> tc':{Rational | tc' >= 0} -> dc:Rational
          -> tcc:{Rational | tcc > 0} -> { bendingRigidity ec tc' dc >= 0 && shearStiffness gc dc tcc >= 0 }
      , rd:Rational -> rd':Rational -> dd:{Rational | dd >= 0} -> sd:{Rational | sd >= 0}
          -> kd:Rational -> gd:Rational -> { massDensityQ (QState rd (psi dd sd kd gd)) (relaxedStateQ rd')
                                             => coreAdmissibleQ (QState rd (psi dd sd kd gd)) (relaxedStateQ rd') }
      , re:Rational -> re':Rational -> de:Rational -> se:Rational
          -> { (coreAdmissibleQ (QState re (psi de se (ratS 1) (ratS 0))) (relaxedStateQ re')
                && coreAdmissibleQ (QState re (psi de se (ratS 0) (ratS 1))) (relaxedStateQ re'))
               => (de >= 0 && se >= 0) } ) @-}
passive_bounds
  :: ( Rational -> Rational -> ()
     , Rational -> Rational -> Rational -> Rational -> Rational -> Rational -> Rational -> ()
     , Rational -> Rational -> Rational -> Rational -> Rational -> ()
     , Rational -> Rational -> Rational -> Rational -> Rational -> Rational -> ()
     , Rational -> Rational -> Rational -> Rational -> () )
passive_bounds = (pbZero, pbConvex, pbSigns, pbForward, pbBackward)
