-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- UMST-Formal: SelfHealingLaws.agda
--
-- Twin of Lean/SelfHealingLaws.lean and Coq/SelfHealingLaws.v: the two laws self-healing development rests on, over
-- exact rationals.
--   (1) a defect class that a gate refuses in every instance stays gated: once the class gate is composed into the
--       admit gate (an event is admitted when both gates admit it), a history that grows by admitted events from a
--       history without an instance carries none at any later step (the safe set h = 0 is forward invariant, from
--       barrier-forward-invariant at γ = 0 applied to the negated count, the count carried as a rational), and a
--       recurrence after the gate refutes the gate's soundness;
--   (2) a repair that erases b bits spends at least b kT ln2Lower, ln2Lower = 6931471803/10^10 the rational lower
--       enclosure of ln 2 (ln 2 a parameter l ≥ ln2Lower, bits carried as rationals, as in UnfoldTermination.agda);
--       two repairs in sequence spend at least the sum of their floors.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module SelfHealingLaws where

open import Data.Bool using (Bool; true; false; _∧_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _-_; -_; _≤_; nonNegative)
open import Data.Rational.Properties
  using ( ≤-refl; ≤-reflexive; ≤-trans; ≤-antisym; +-mono-≤; +-identityˡ; +-identityʳ; +-assoc; +-comm
        ; *-distribʳ-+; *-identityˡ; +-inverseʳ; nonNegative⁻¹ )
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; cong₂; subst)
  renaming (trans to ≡-trans)
open import LearningLoopLaws using (barrier-forward-invariant)
open import UnfoldTermination using (ln2Lower; erase-spend-ge-enclosure)

------------------------------------------------------------------------
-- 2. A repair spends the enclosed Landauer floor

-- Law 2: a repair erasing b of bits bits, the erasure costing at least bits kT l with l ≥ ln2Lower, spends at least
-- b kT ln2Lower.
repair-spend-ge-enclosure : ∀ (kT l W b bits : ℚ) → 0ℚ ≤ kT → 0ℚ ≤ ln2Lower → 0ℚ ≤ bits → ln2Lower ≤ l → b ≤ bits →
  bits * (kT * l) ≤ W → b * (kT * ln2Lower) ≤ W
repair-spend-ge-enclosure = erase-spend-ge-enclosure

-- Law 2: two repairs in sequence at one bath spend at least the sum of their floors.
repairs-compose-spend : ∀ (kT l W₁ W₂ b₁ b₂ bits₁ bits₂ : ℚ) → 0ℚ ≤ kT → 0ℚ ≤ ln2Lower → 0ℚ ≤ bits₁ → 0ℚ ≤ bits₂ →
  ln2Lower ≤ l → b₁ ≤ bits₁ → b₂ ≤ bits₂ → bits₁ * (kT * l) ≤ W₁ → bits₂ * (kT * l) ≤ W₂ →
  (b₁ + b₂) * (kT * ln2Lower) ≤ W₁ + W₂
repairs-compose-spend kT l W₁ W₂ b₁ b₂ bits₁ bits₂ hk hlo hbits₁ hbits₂ hl hb₁ hb₂ h₁ h₂ =
  ≤-trans (≤-reflexive (*-distribʳ-+ (kT * ln2Lower) b₁ b₂))
    (+-mono-≤ (repair-spend-ge-enclosure kT l W₁ b₁ bits₁ hk hlo hbits₁ hl hb₁ h₁)
              (repair-spend-ge-enclosure kT l W₂ b₂ bits₂ hk hlo hbits₂ hl hb₂ h₂))

------------------------------------------------------------------------
-- 1. A gated defect class stays gated

module Gate {E : Set} where

  -- A gate g refuses every instance of the defect class D.
  refusesClass : (E → Bool) → (E → Bool) → Set
  refusesClass g D = ∀ e → D e ≡ true → g e ≡ false

  -- The admit gate with the class gate composed in: both gates must admit the event.
  composedAdmit : (E → Bool) → (E → Bool) → E → Bool
  composedAdmit base g e = base e ∧ g e

  composedAdmit-gate : ∀ base g e → composedAdmit base g e ≡ true → g e ≡ true
  composedAdmit-gate base g e h with base e | g e
  ... | true  | true  = refl
  ... | true  | false = h
  ... | false | _     = ⊥-elim (false≢true h)
    where
      false≢true : false ≡ true → ⊥
      false≢true ()

  -- The instances of the class D in a history, as a rational: the value of h of the safe set h = 0.
  bit : Bool → ℚ
  bit true  = 1ℚ
  bit false = 0ℚ

  defects : (E → Bool) → List E → ℚ
  defects D []       = 0ℚ
  defects D (e ∷ es) = bit (D e) + defects D es

  0≤1 : 0ℚ ≤ 1ℚ
  0≤1 = nonNegative⁻¹ 1ℚ

  0≤bit : ∀ b → 0ℚ ≤ bit b
  0≤bit true  = 0≤1
  0≤bit false = ≤-refl

  defects-nonneg : ∀ D h → 0ℚ ≤ defects D h
  defects-nonneg D []       = ≤-refl
  defects-nonneg D (e ∷ es) =
    ≤-trans (≤-reflexive (sym (+-identityˡ 0ℚ))) (+-mono-≤ (0≤bit (D e)) (defects-nonneg D es))

  -- A history grown by one event gains the event's instance, if it is one.
  defects-snoc : ∀ D h e → defects D (h ++ e ∷ []) ≡ defects D h + bit (D e)
  defects-snoc D []       e = ≡-trans (+-identityʳ (bit (D e))) (sym (+-identityˡ (bit (D e))))
  defects-snoc D (x ∷ xs) e =
    ≡-trans (cong (bit (D x) +_) (defects-snoc D xs e)) (sym (+-assoc (bit (D x)) (defects D xs) (bit (D e))))

  -- An event the composed gate admits is no instance of a class the class gate refuses.
  admitted-is-no-instance : ∀ base g D e → refusesClass g D → composedAdmit base g e ≡ true → D e ≡ false
  admitted-is-no-instance base g D e hr hadm with D e in eq
  ... | false = refl
  ... | true  = ⊥-elim (true≢false (≡-trans (sym (composedAdmit-gate base g e hadm)) (hr e eq)))
    where
      true≢false : true ≡ false → ⊥
      true≢false ()

  -- Law 1: the history that grows by admitted events from a clean history carries no instance at any later step.
  gated-class-stays-gated : ∀ base g D → refusesClass g D → ∀ (hist : ℕ → List E) (ev : ℕ → E) →
    (∀ k → hist (suc k) ≡ hist k ++ ev k ∷ []) → (∀ k → composedAdmit base g (ev k) ≡ true) →
    defects D (hist 0) ≡ 0ℚ → ∀ k → defects D (hist k) ≡ 0ℚ
  gated-class-stays-gated base g D hr hist ev hstep hadm h0 k = ≤-antisym c≤0 (defects-nonneg D (hist k))
    where
      b : ℕ → ℚ
      b j = - defects D (hist j)

      same : ∀ j → defects D (hist (suc j)) ≡ defects D (hist j)
      same j =
        ≡-trans (cong (defects D) (hstep j))
          (≡-trans (defects-snoc D (hist j) (ev j))
            (≡-trans (cong (λ x → defects D (hist j) + bit x) (admitted-is-no-instance base g D (ev j) hr (hadm j)))
              (+-identityʳ (defects D (hist j)))))

      hb : ∀ j → (1ℚ - 0ℚ) * b j ≤ b (suc j)
      hb j = ≤-trans (≤-reflexive (*-identityˡ (b j))) (≤-reflexive (cong (λ x → - x) (sym (same j))))

      hb0 : 0ℚ ≤ b 0
      hb0 = ≤-reflexive (sym (cong (λ x → - x) h0))

      inv : 0ℚ ≤ b k
      inv = barrier-forward-invariant b 0ℚ 0≤1 hb hb0 k

      c : ℚ
      c = defects D (hist k)

      c≤0 : c ≤ 0ℚ
      c≤0 = ≤-trans (≤-reflexive (sym (+-identityʳ c)))
              (≤-trans (+-mono-≤ (≤-refl {c}) inv) (≤-reflexive (+-inverseʳ c)))

  -- Law 1: a recurrence after the gate refutes the gate's soundness: an admitted instance of the class contradicts
  -- a class gate that refuses every instance.
  recurrence-refutes-gate : ∀ base g D e → composedAdmit base g e ≡ true → D e ≡ true → refusesClass g D → ⊥
  recurrence-refutes-gate base g D e hadm hinst hr = true≢false (≡-trans (sym hinst) (admitted-is-no-instance base g D e hr hadm))
    where
      true≢false : true ≡ false → ⊥
      true≢false ()

  -- Law 1: a history that grows by admitted events from a clean history and later carries an instance refutes the
  -- gate's soundness.
  recurrence-in-history-refutes-gate : ∀ base g D (hist : ℕ → List E) (ev : ℕ → E) →
    (∀ k → hist (suc k) ≡ hist k ++ ev k ∷ []) → (∀ k → composedAdmit base g (ev k) ≡ true) →
    defects D (hist 0) ≡ 0ℚ → ∀ k → (defects D (hist k) ≡ 0ℚ → ⊥) → refusesClass g D → ⊥
  recurrence-in-history-refutes-gate base g D hist ev hstep hadm h0 k hk hr =
    hk (gated-class-stays-gated base g D hr hist ev hstep hadm h0 k)
