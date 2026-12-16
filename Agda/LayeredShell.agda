-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- LayeredShell (FORMAL-LAYERED-SHELL-TRANSITION) — instance theorem
-- template: a layered shell compressed by a membrane is a SecondLaw
-- transition through the passive route when each layer's free energy
-- ψ is convex in thickness (twin of Lean/LayeredShell.lean and
-- Coq/LayeredShell.v). Checked with --safe.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module LayeredShell where

open import Data.List using (List; []; _∷_)
open import Data.Product using (_×_)
open import Data.Rational using (ℚ; 0ℚ; _≤_; _+_; _*_; _-_; -_)
open import Data.Rational.Properties using (≤-refl; ≤-trans; +-mono-≤; +-monoˡ-≤; +-identityˡ)
open import Data.Rational.Solver using (module +-*-Solver)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst₂)

open import Concrete.Gate using (ThermodynamicState)
open import Process using (SecondLaw; transition; thermodynamic)
open import Convex.PassiveRoute using (MassBall; GsmDissipationPotential)
open import ConvexPhiChannels using (multiDissipationPower; multi-dissipation-nonneg;
  inequality-secondLaw)

open ThermodynamicState using (free-energy)
open +-*-Solver

------------------------------------------------------------------------
-- Thickness-convex layer and secant-tangent step bound
------------------------------------------------------------------------

record ThicknessConvexLayer : Set where
  field
    layer-ψ      : ℚ → ℚ
    layer-dψ     : ℚ → ℚ
    layer-convex : ∀ t₁ t₂ → layer-ψ t₁ + layer-dψ t₁ * (t₂ - t₁) ≤ layer-ψ t₂

open ThicknessConvexLayer

-- Secant-tangent upper bound: ψ(tNew) − ψ(tOld) ≤ dψ(tNew)·(tNew − tOld).
layer-convex-step-bound : ∀ L tOld tNew →
  layer-ψ L tNew - layer-ψ L tOld ≤ layer-dψ L tNew * (tNew - tOld)
layer-convex-step-bound L tOld tNew =
  subst₂ _≤_ (e₁ (layer-ψ L tNew) (layer-ψ L tOld) (layer-dψ L tNew) tOld tNew)
             (e₂ (layer-ψ L tOld) (layer-dψ L tNew) tOld tNew)
             (+-monoˡ-≤ (layer-dψ L tNew * (tNew - tOld) - layer-ψ L tOld) (layer-convex L tNew tOld))
  where
    e₁ : ∀ a b d x y → (a + d * (x - y)) + (d * (y - x) - b) ≡ a - b
    e₁ = solve 5 (λ a b d x y → (a :+ d :* (x :- y)) :+ (d :* (y :- x) :- b) := a :- b) refl
    e₂ : ∀ b d x y → b + (d * (y - x) - b) ≡ d * (y - x)
    e₂ = solve 4 (λ b d x y → b :+ (d :* (y :- x) :- b) := d :* (y :- x)) refl

------------------------------------------------------------------------
-- Layered shell profile and traction work
------------------------------------------------------------------------

record LayerStep : Set where
  field
    step-layer : ThicknessConvexLayer
    step-tOld  : ℚ
    step-tNew  : ℚ

open LayerStep

shellFreeEnergyOld : List LayerStep → ℚ
shellFreeEnergyOld []         = 0ℚ
shellFreeEnergyOld (s ∷ rest) = layer-ψ (step-layer s) (step-tOld s) + shellFreeEnergyOld rest

shellFreeEnergyNew : List LayerStep → ℚ
shellFreeEnergyNew []         = 0ℚ
shellFreeEnergyNew (s ∷ rest) = layer-ψ (step-layer s) (step-tNew s) + shellFreeEnergyNew rest

membraneTractionWork : List LayerStep → ℚ
membraneTractionWork []         = 0ℚ
membraneTractionWork (s ∷ rest) =
  layer-dψ (step-layer s) (step-tNew s) * (step-tNew s - step-tOld s) + membraneTractionWork rest

-- Summing convexity across all layers bounds total Δψ by membrane traction work.
layered-shell-convex-sum : ∀ ls →
  shellFreeEnergyNew ls - shellFreeEnergyOld ls ≤ membraneTractionWork ls
layered-shell-convex-sum []         = ≤-refl
layered-shell-convex-sum (s ∷ rest) =
  subst₂ _≤_
    (e (layer-ψ (step-layer s) (step-tNew s)) (shellFreeEnergyNew rest)
       (layer-ψ (step-layer s) (step-tOld s)) (shellFreeEnergyOld rest))
    refl
    (+-mono-≤ (layer-convex-step-bound (step-layer s) (step-tOld s) (step-tNew s))
              (layered-shell-convex-sum rest))
  where
    e : ∀ a b c d → (a - c) + (b - d) ≡ (a + b) - (c + d)
    e = solve 4 (λ a b c d → (a :- c) :+ (b :- d) := (a :+ b) :- (c :+ d)) refl

------------------------------------------------------------------------
-- Instance theorem template: passive and multi-channel SecondLaw transition
------------------------------------------------------------------------

layered-shell-membrane-transition : ∀ ls {D old new} →
  MassBall old new →
  free-energy old ≡ shellFreeEnergyOld ls →
  free-energy new ≡ shellFreeEnergyNew ls →
  0ℚ ≤ D →
  membraneTractionWork ls + D ≤ 0ℚ →
  SecondLaw transition (thermodynamic old new)
layered-shell-membrane-transition ls {D} {old} {new} hm hOld hNew hD hMem =
  inequality-secondLaw (record { mass = hm ; dNonneg = hD ; balance = hbal })
  where
    hsum : (free-energy new - free-energy old) + D ≤ membraneTractionWork ls + D
    hsum = subst₂ _≤_ (cong-sub hNew hOld) refl (+-monoˡ-≤ D (layered-shell-convex-sum ls))
      where
        cong-sub : ∀ {a b c d} → a ≡ b → c ≡ d → (b - d) + D ≡ (a - c) + D
        cong-sub refl refl = refl
    hbal : (free-energy new - free-energy old) + D ≤ 0ℚ
    hbal = ≤-trans hsum hMem

layered-shell-multichannel-transition : ∀ ls chs {old new} →
  MassBall old new →
  free-energy old ≡ shellFreeEnergyOld ls →
  free-energy new ≡ shellFreeEnergyNew ls →
  membraneTractionWork ls + multiDissipationPower chs ≤ 0ℚ →
  SecondLaw transition (thermodynamic old new)
layered-shell-multichannel-transition ls chs hm hOld hNew hMem =
  layered-shell-membrane-transition ls hm hOld hNew (multi-dissipation-nonneg chs) hMem
