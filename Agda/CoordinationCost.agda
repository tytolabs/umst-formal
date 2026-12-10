-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --safe #-}

-- | Constructive Agda twin of Lean/CoordinationCost.lean (all 39 theorems).
module CoordinationCost where

open import Data.List using (List; []; _∷_; foldr)
open import Data.Product using (_×_; _,_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _-_; _≤_; _<_; nonNegative; positive)
import Data.Rational.Properties as ℚP
open import Data.Rational.Solver using (module +-*-Solver)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; subst)
  renaming (trans to ≡-trans)

open +-*-Solver

-- Rational constants module (parameterised by positive kB, ln2, invLn2, invC2 with ln2 * invLn2 ≡ 1ℚ).
record CoordConsts : Set where
  field
    kB      : ℚ
    ln2     : ℚ
    invLn2  : ℚ
    invC2   : ℚ
    kB-pos  : 0ℚ < kB
    ln2-pos : 0ℚ < ln2
    invLn2-pos : 0ℚ < invLn2
    ln2-inv : ln2 * invLn2 ≡ 1ℚ

module CoordLaws (C : CoordConsts) where
  open CoordConsts C

  landauerBitEnergy : ℚ → ℚ
  landauerBitEnergy T = (kB * T) * ln2

  landauerEnergyAt : ℚ → ℚ
  landauerEnergyAt T = (kB * T) * ln2

  massEquivalent : ℚ → ℚ
  massEquivalent T = landauerBitEnergy T * invC2

  listSum : List ℚ → ℚ
  listSum = foldr _+_ 0ℚ

  record JointDist : Set where
    constructor mkJD
    field
      hX hY hXY : ℚ

  productJoint : ℚ → ℚ → JointDist
  productJoint x y = mkJD x y (x + y)

  mutualInformation : JointDist → ℚ
  mutualInformation J = (JointDist.hX J + JointDist.hY J) - JointDist.hXY J

  mutualInformationBits : JointDist → ℚ
  mutualInformationBits J = mutualInformation J * invLn2

  measurementEnergyLowerBound : ℚ → JointDist → ℚ
  measurementEnergyLowerBound T J = (kB * T) * mutualInformation J

  coordinationSavingJoules : ℚ → ℚ → ℚ
  coordinationSavingJoules miBits T = landauerBitEnergy T * miBits

  landauerCostJoules : ℚ → ℚ → ℚ
  landauerCostJoules = coordinationSavingJoules

  coordinationMassEquivalentKg : ℚ → ℚ → ℚ
  coordinationMassEquivalentKg miBits T = massEquivalent T * miBits

  multiInformationNats : List ℚ → ℚ → ℚ
  multiInformationNats ms j = listSum ms - j

  multiInformationBits : List ℚ → ℚ → ℚ
  multiInformationBits ms j = multiInformationNats ms j * invLn2

  coordinationSavingGlobalJoules : ℚ → ℚ → ℚ
  coordinationSavingGlobalJoules = coordinationSavingJoules

  globalCoordinationSavingJoules : ℚ → ℚ → ℚ
  globalCoordinationSavingJoules = coordinationSavingGlobalJoules

  independentMinusJointDelta : ℚ → ℚ → ℚ → ℚ
  independentMinusJointDelta ind j T =
    coordinationSavingJoules ind T - coordinationSavingJoules j T

  record CoordinationReport : Set where
    constructor mkCR
    field
      rMiBits rTemp rSaving rMass : ℚ

  mkReport : ℚ → ℚ → CoordinationReport
  mkReport miBits T =
    mkCR miBits T (coordinationSavingJoules miBits T) (coordinationMassEquivalentKg miBits T)

  mkGlobalReport : ℚ → ℚ → CoordinationReport
  mkGlobalReport = mkReport

  record PhysicalMiChannel : Set where
    constructor mkPMC
    field
      joint : JointDist

  physicalMiBits : PhysicalMiChannel → ℚ
  physicalMiBits ch = mutualInformationBits (PhysicalMiChannel.joint ch)

  record PhysicalMultiInfoChannel : Set where
    constructor mkPMIC
    field
      marginals : List ℚ
      jointH    : ℚ

  physicalMultiInfoBits : PhysicalMultiInfoChannel → ℚ
  physicalMultiInfoBits ch =
    multiInformationBits (PhysicalMultiInfoChannel.marginals ch) (PhysicalMultiInfoChannel.jointH ch)

  physicalMultiInfoChannel-pair : JointDist → PhysicalMultiInfoChannel
  physicalMultiInfoChannel-pair J = mkPMIC (JointDist.hX J ∷ JointDist.hY J ∷ []) (JointDist.hXY J)

  mul-nn : ∀ {x y : ℚ} → 0ℚ ≤ x → 0ℚ ≤ y → 0ℚ ≤ x * y
  mul-nn {x} hx hy =
    subst (_≤ x * _) (ℚP.*-zeroʳ x) (ℚP.*-monoˡ-≤-nonNeg x {{nonNegative hx}} hy)

  mul-pos : ∀ {x y : ℚ} → 0ℚ < x → 0ℚ < y → 0ℚ < x * y
  mul-pos {x} hx hy =
    subst (_< x * _) (ℚP.*-zeroʳ x) (ℚP.*-monoʳ-<-pos x {{positive hx}} hy)

  -- ---- All 39 Theorems ----

  landauerBitEnergy-eq-landauerEnergyAt : ∀ T → landauerBitEnergy T ≡ landauerEnergyAt T
  landauerBitEnergy-eq-landauerEnergyAt _ = refl

  coordinationSaving-eq-landauerCost : ∀ mi T → coordinationSavingJoules mi T ≡ landauerCostJoules mi T
  coordinationSaving-eq-landauerCost _ _ = refl

  coordinationSaving-eq-landauerEnergyAt : ∀ mi T → coordinationSavingJoules mi T ≡ mi * landauerEnergyAt T
  coordinationSaving-eq-landauerEnergyAt mi T = ℚP.*-comm (landauerBitEnergy T) mi

  coordinationSaving-zero : ∀ T → coordinationSavingJoules 0ℚ T ≡ 0ℚ
  coordinationSaving-zero T = ℚP.*-zeroʳ (landauerBitEnergy T)

  coordinationSaving-linear : ∀ a mi T → coordinationSavingJoules (a * mi) T ≡ a * coordinationSavingJoules mi T
  coordinationSaving-linear a mi T =
    solve 3 (λ x y z → z :* (x :* y) := x :* (z :* y)) refl a mi (landauerBitEnergy T)

  coordinationSaving-additive : ∀ m1 m2 T →
    coordinationSavingJoules (m1 + m2) T ≡ coordinationSavingJoules m1 T + coordinationSavingJoules m2 T
  coordinationSaving-additive m1 m2 T = ℚP.*-distribˡ-+ (landauerBitEnergy T) m1 m2

  coordinationSaving-one-bit : ∀ T → coordinationSavingJoules 1ℚ T ≡ landauerBitEnergy T
  coordinationSaving-one-bit T = ℚP.*-identityʳ (landauerBitEnergy T)

  coordinationSaving-temp-scaling : ∀ mi a T → 0ℚ < a →
    coordinationSavingJoules mi (a * T) ≡ a * coordinationSavingJoules mi T
  coordinationSaving-temp-scaling mi a T _ =
    solve 5 (λ x y z u v → ((u :* (y :* z)) :* v) :* x := y :* (((u :* z) :* v) :* x)) refl mi a T kB ln2

  coordinationMassEquivalent-eq-div : ∀ mi T →
    coordinationMassEquivalentKg mi T ≡ coordinationSavingJoules mi T * invC2
  coordinationMassEquivalent-eq-div mi T =
    solve 3 (λ x y z → (x :* y) :* z := (x :* z) :* y) refl (landauerBitEnergy T) invC2 mi

  coordinationMassEquivalent-temp-scaling : ∀ mi a T → 0ℚ < a →
    coordinationMassEquivalentKg mi (a * T) ≡ a * coordinationMassEquivalentKg mi T
  coordinationMassEquivalent-temp-scaling mi a T ha =
    ≡-trans (coordinationMassEquivalent-eq-div mi (a * T))
      (≡-trans (cong (_* invC2) (coordinationSaving-temp-scaling mi a T ha))
        (≡-trans (ℚP.*-assoc a (coordinationSavingJoules mi T) invC2)
          (cong (a *_) (sym (coordinationMassEquivalent-eq-div mi T)))))

  multiInformationNats-eq-sum-sub : ∀ m j → multiInformationNats (m ∷ []) j ≡ m - j
  multiInformationNats-eq-sum-sub m j = cong (_- j) (ℚP.+-identityʳ m)

  multiInformationNats-pair : ∀ x y j → multiInformationNats (x ∷ y ∷ []) j ≡ (x + y) - j
  multiInformationNats-pair x y j = cong (λ s → (x + s) - j) (ℚP.+-identityʳ y)

  multiInformationBits-pair : ∀ x y j → multiInformationBits (x ∷ y ∷ []) j ≡ ((x + y) - j) * invLn2
  multiInformationBits-pair x y j = cong (_* invLn2) (multiInformationNats-pair x y j)

  multiInformationNats-zero : ∀ ms j → listSum ms ≡ j → multiInformationNats ms j ≡ 0ℚ
  multiInformationNats-zero ms j h =
    ≡-trans (cong (_- j) h) (ℚP.+-inverseʳ j)

  multiInformationBits-zero : ∀ ms j → listSum ms ≡ j → multiInformationBits ms j ≡ 0ℚ
  multiInformationBits-zero ms j h =
    ≡-trans (cong (_* invLn2) (multiInformationNats-zero ms j h)) (ℚP.*-zeroˡ invLn2)

  multiInformationNats-nonneg : ∀ ms j → j ≤ listSum ms → 0ℚ ≤ multiInformationNats ms j
  multiInformationNats-nonneg ms j h =
    subst (_≤ listSum ms - j) (ℚP.+-inverseʳ j) (ℚP.+-monoˡ-≤ (- j) h)
    where open Data.Rational using (-_)

  multiInformationBits-nonneg : ∀ ms j → j ≤ listSum ms → 0ℚ ≤ multiInformationBits ms j
  multiInformationBits-nonneg ms j h =
    mul-nn (multiInformationNats-nonneg ms j h) (ℚP.<⇒≤ invLn2-pos)

  multiInformationBits-pair-eq-mutualInformationBits : ∀ J →
    multiInformationBits (JointDist.hX J ∷ JointDist.hY J ∷ []) (JointDist.hXY J) ≡ mutualInformationBits J
  multiInformationBits-pair-eq-mutualInformationBits J =
    multiInformationBits-pair (JointDist.hX J) (JointDist.hY J) (JointDist.hXY J)

  physicalMultiInfoBits-pair-eq : ∀ J →
    physicalMultiInfoBits (physicalMultiInfoChannel-pair J) ≡ mutualInformationBits J
  physicalMultiInfoBits-pair-eq = multiInformationBits-pair-eq-mutualInformationBits

  multiInformationBits-pair-product-zero : ∀ x y →
    multiInformationBits (x ∷ y ∷ []) (JointDist.hXY (productJoint x y)) ≡ 0ℚ
  multiInformationBits-pair-product-zero x y =
    multiInformationBits-zero (x ∷ y ∷ []) (x + y) (cong (x +_) (ℚP.+-identityʳ y))

  globalCoordinationSaving-eq-pairwise : ∀ mi T →
    globalCoordinationSavingJoules mi T ≡ coordinationSavingJoules mi T
  globalCoordinationSaving-eq-pairwise _ _ = refl

  coordinationSavingGlobal-linear : ∀ a mi T →
    coordinationSavingGlobalJoules (a * mi) T ≡ a * coordinationSavingGlobalJoules mi T
  coordinationSavingGlobal-linear = coordinationSaving-linear

  coordinationSavingGlobal-zero : ∀ T → coordinationSavingGlobalJoules 0ℚ T ≡ 0ℚ
  coordinationSavingGlobal-zero = coordinationSaving-zero

  coordinationSavingGlobal-physical-zero : ∀ T x y →
    coordinationSavingGlobalJoules
      (physicalMultiInfoBits (mkPMIC (x ∷ y ∷ []) (JointDist.hXY (productJoint x y)))) T ≡ 0ℚ
  coordinationSavingGlobal-physical-zero T x y =
    ≡-trans (cong (λ m → coordinationSavingGlobalJoules m T) (multiInformationBits-pair-product-zero x y))
            (coordinationSavingGlobal-zero T)

  global-floor-pair-agrees : ∀ T J →
    coordinationSavingGlobalJoules (physicalMultiInfoBits (physicalMultiInfoChannel-pair J)) T ≡
      coordinationSavingJoules (mutualInformationBits J) T
  global-floor-pair-agrees T J =
    cong (λ m → coordinationSavingJoules m T) (physicalMultiInfoBits-pair-eq J)

  mkGlobalReport-saving : ∀ mi T →
    CoordinationReport.rSaving (mkGlobalReport mi T) ≡ coordinationSavingGlobalJoules mi T
  mkGlobalReport-saving _ _ = refl

  independent-minus-joint-eq-mi-delta : ∀ ind j T →
    independentMinusJointDelta ind j T ≡ coordinationSavingJoules (ind - j) T
  independent-minus-joint-eq-mi-delta ind j T =
    solve 3 (λ e x y → e :* x :- e :* y := e :* (x :- y)) refl (landauerBitEnergy T) ind j

  independent-minus-joint-zero-joint : ∀ ind T →
    independentMinusJointDelta ind 0ℚ T ≡ coordinationSavingJoules ind T
  independent-minus-joint-zero-joint ind T =
    ≡-trans (independent-minus-joint-eq-mi-delta ind 0ℚ T)
            (cong (λ m → coordinationSavingJoules m T) (ℚP.+-identityʳ ind))

  mkReport-saving : ∀ mi T →
    CoordinationReport.rSaving (mkReport mi T) ≡ coordinationSavingJoules mi T
  mkReport-saving _ _ = refl

  mkReport-mass-equiv : ∀ mi T →
    CoordinationReport.rMass (mkReport mi T) ≡ coordinationMassEquivalentKg mi T
  mkReport-mass-equiv _ _ = refl

  mkReport-fields : ∀ mi T →
    CoordinationReport.rMiBits (mkReport mi T) ≡ mi ×
    CoordinationReport.rTemp (mkReport mi T) ≡ T
  mkReport-fields _ _ = refl , refl

  mutualInformationBits-product-zero : ∀ x y → mutualInformationBits (productJoint x y) ≡ 0ℚ
  mutualInformationBits-product-zero x y =
    ≡-trans (cong (_* invLn2) (ℚP.+-inverseʳ (x + y))) (ℚP.*-zeroˡ invLn2)

  physicalMiBits-product-zero : ∀ x y → physicalMiBits (mkPMC (productJoint x y)) ≡ 0ℚ
  physicalMiBits-product-zero = mutualInformationBits-product-zero

  coordinationSaving-physical-zero : ∀ T x y →
    coordinationSavingJoules (physicalMiBits (mkPMC (productJoint x y))) T ≡ 0ℚ
  coordinationSaving-physical-zero T x y =
    ≡-trans (cong (λ m → coordinationSavingJoules m T) (physicalMiBits-product-zero x y))
            (coordinationSaving-zero T)

  coordinationSaving-nonneg : ∀ mi T → 0ℚ ≤ mi → 0ℚ ≤ T → 0ℚ ≤ coordinationSavingJoules mi T
  coordinationSaving-nonneg mi T hmi hT =
    mul-nn (mul-nn (mul-nn (ℚP.<⇒≤ kB-pos) hT) (ℚP.<⇒≤ ln2-pos)) hmi

  coordinationSaving-pos : ∀ mi T → 0ℚ < mi → 0ℚ < T → 0ℚ < coordinationSavingJoules mi T
  coordinationSaving-pos mi T hmi hT =
    mul-pos (mul-pos (mul-pos kB-pos hT) ln2-pos) hmi

  zero-mi-zero-saving : ∀ T x y →
    coordinationSavingJoules (mutualInformationBits (productJoint x y)) T ≡ 0ℚ
  zero-mi-zero-saving T x y =
    ≡-trans (cong (λ m → coordinationSavingJoules m T) (mutualInformationBits-product-zero x y))
            (coordinationSaving-zero T)

  classical-measurement-floor-agrees : ∀ T J →
    measurementEnergyLowerBound T J ≡ coordinationSavingJoules (mutualInformationBits J) T
  classical-measurement-floor-agrees T J =
    ≡-trans (sym (ℚP.*-identityʳ ((kB * T) * mutualInformation J)))
      (≡-trans (cong (((kB * T) * mutualInformation J) *_) (sym ln2-inv))
        (solve 4 (λ kT mi l il → (kT :* mi) :* (l :* il) := (kT :* l) :* (mi :* il))
               refl (kB * T) (mutualInformation J) ln2 invLn2))

  physical-channel-floor-agrees : ∀ T ch →
    measurementEnergyLowerBound T (PhysicalMiChannel.joint ch) ≡
      coordinationSavingJoules (physicalMiBits ch) T
  physical-channel-floor-agrees T ch = classical-measurement-floor-agrees T (PhysicalMiChannel.joint ch)
