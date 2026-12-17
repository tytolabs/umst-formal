-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# OPTIONS --safe #-}

module StorageReclaim where

open import Data.Rational using (ℚ; _+_; _-_; -_; _⊓_; _≤_; _<_; 0ℚ)
import Data.Rational.Properties as ℚP
open import Data.Rational.Solver using (module +-*-Solver)
open import Data.Product using (_×_; _,_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)
open import LoopHealing using (heal-preserves-admitted-history)

open +-*-Solver

record StorageState : Set where
  constructor mkStorageState
  field
    liveBytes      : ℚ
    ephemeralBytes : ℚ

open StorageState

reclaimEphemeral : StorageState → ℚ → StorageState
reclaimEphemeral s reclaimed = mkStorageState (liveBytes s) (ephemeralBytes s - reclaimed)

storageCbfBarrier : ℚ → ℚ → ℚ → ℚ → ℚ
storageCbfBarrier free floor tMax tDisk = (free - floor) ⊓ (tMax - tDisk)

reclaim-preserves-live-work :
  ∀ s reclaimed → 0ℚ ≤ reclaimed → reclaimed ≤ ephemeralBytes s →
  (liveBytes (reclaimEphemeral s reclaimed) ≡ liveBytes s) ×
  (liveBytes s ≤ liveBytes (reclaimEphemeral s reclaimed))
reclaim-preserves-live-work s reclaimed _ _ =
  refl ,
  subst (λ u → liveBytes s ≤ u) (ℚP.+-identityʳ (liveBytes s))
        (heal-preserves-admitted-history (liveBytes s) 0ℚ ℚP.≤-refl)

reclaim-restores-cbf-barrier :
  ∀ free floor tMax tDisk margin reclaimed thermalGain →
  storageCbfBarrier free floor tMax tDisk < margin →
  0ℚ < reclaimed → 0ℚ < thermalGain →
  storageCbfBarrier free floor tMax tDisk <
  storageCbfBarrier (free + reclaimed) floor tMax (tDisk - thermalGain)
reclaim-restores-cbf-barrier free floor tMax tDisk _ reclaimed thermalGain _ hRec hTh =
  let hA : free - floor < (free + reclaimed) - floor
      hA = subst (λ u → u < (free + reclaimed) - floor)
                 (solve 2 (λ vf vfl → (vf :- vfl) :+ con 0ℚ := vf :- vfl) refl free floor)
                 (subst (λ u → (free - floor) + 0ℚ < u)
                        (solve 3 (λ vf vfl vr → (vf :- vfl) :+ vr := (vf :+ vr) :- vfl) refl free floor reclaimed)
                        (ℚP.+-monoʳ-< (free - floor) hRec))
      hB : tMax - tDisk < tMax - (tDisk - thermalGain)
      hB = subst (λ u → u < tMax - (tDisk - thermalGain))
                 (solve 2 (λ vm vd → (vm :- vd) :+ con 0ℚ := vm :- vd) refl tMax tDisk)
                 (subst (λ u → (tMax - tDisk) + 0ℚ < u)
                        (solve 3 (λ vm vd vg → (vm :- vd) :+ vg := vm :- (vd :- vg)) refl tMax tDisk thermalGain)
                        (ℚP.+-monoʳ-< (tMax - tDisk) hTh))
      h1 : storageCbfBarrier free floor tMax tDisk < (free + reclaimed) - floor
      h1 = ℚP.≤-<-trans (ℚP.p⊓q≤p (free - floor) (tMax - tDisk)) hA
      h2 : storageCbfBarrier free floor tMax tDisk < tMax - (tDisk - thermalGain)
      h2 = ℚP.≤-<-trans (ℚP.p⊓q≤q (free - floor) (tMax - tDisk)) hB
  in min-lt h1 h2
  where
    open import Data.Sum using (inj₁; inj₂)
    min-lt : ∀ {x a b} → x < a → x < b → x < a ⊓ b
    min-lt {x} {a} {b} ha hb with ℚP.≤-total a b
    ... | inj₁ a≤b =
      let eq : a ⊓ b ≡ a
          eq = ℚP.≤-antisym (ℚP.p⊓q≤p a b) (ℚP.⊓-glb ℚP.≤-refl a≤b)
      in subst (λ u → x < u) (sym eq) ha
      where open import Relation.Binary.PropositionalEquality using (sym)
    ... | inj₂ b≤a =
      let eq : a ⊓ b ≡ b
          eq = ℚP.≤-antisym (ℚP.p⊓q≤q a b) (ℚP.⊓-glb b≤a ℚP.≤-refl)
      in subst (λ u → x < u) (sym eq) hb
      where open import Relation.Binary.PropositionalEquality using (sym)

reclaim-second-law-monotone :
  ∀ dRebuild dSavedStall →
  (((dRebuild ≤ dSavedStall) → (dRebuild - dSavedStall ≤ 0ℚ)) ×
   ((dRebuild - dSavedStall ≤ 0ℚ) → (dRebuild ≤ dSavedStall))) ×
  (dSavedStall < dRebuild → ¬ (dRebuild ≤ dSavedStall))
reclaim-second-law-monotone dRebuild dSavedStall =
  (fwd , bwd) , ref
  where
    fwd : dRebuild ≤ dSavedStall → dRebuild - dSavedStall ≤ 0ℚ
    fwd h =
      subst (λ u → u ≤ 0ℚ)
            (solve 2 (λ a b → a :+ (:- b) := a :- b) refl dRebuild dSavedStall)
            (subst (λ u → dRebuild + (- dSavedStall) ≤ u)
                   (solve 1 (λ b → b :+ (:- b) := con 0ℚ) refl dSavedStall)
                   (ℚP.+-monoˡ-≤ (- dSavedStall) h))
    bwd : dRebuild - dSavedStall ≤ 0ℚ → dRebuild ≤ dSavedStall
    bwd h =
      subst (λ u → u ≤ dSavedStall)
            (solve 2 (λ a b → (a :- b) :+ b := a) refl dRebuild dSavedStall)
            (subst (λ u → (dRebuild - dSavedStall) + dSavedStall ≤ u)
                   (solve 1 (λ b → con 0ℚ :+ b := b) refl dSavedStall)
                   (ℚP.+-monoˡ-≤ dSavedStall h))
    ref : dSavedStall < dRebuild → ¬ (dRebuild ≤ dSavedStall)
    ref hLt hLe = ℚP.<-irrefl refl (ℚP.<-≤-trans hLt hLe)
