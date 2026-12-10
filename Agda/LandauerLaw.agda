-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: MIT
------------------------------------------------------------------------
-- UMST-Formal: LandauerLaw.agda — the entropy of the uniform bit (twin of LandauerLaw.uniformBinaryEntropy in
-- Lean/LandauerLaw.lean and shannon2_uniform2 in Coq/Process.v).
--
-- The standard library has no real logarithm, so the statement is made for every logarithm: any function on the
-- positive rationals that turns products into sums. Under it the uniform distribution on two states, with masses
-- ½ and ½, has Shannon entropy −(½·log ½ + ½·log ½) = log 2. With the natural logarithm this is ln 2.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module LandauerLaw where

open import Data.Rational using (ℚ; 0ℚ; 1ℚ; ½; _+_; _*_; -_; Positive)
open import Data.Rational.Solver using (module +-*-Solver)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

open +-*-Solver

two : ℚ
two = 1ℚ + 1ℚ

-- Shannon entropy (nats, for the logarithm `log`) of the distribution with masses p and 1 − p.
binaryEntropy : (ℚ → ℚ) → ℚ → ℚ → ℚ
binaryEntropy log p q = - (p * log p + q * log q)

-- The uniform bit has entropy log 2 under every logarithm.
uniformBinaryEntropy : (log : ℚ → ℚ) →
  (log-mul : ∀ x y → .{{_ : Positive x}} → .{{_ : Positive y}} → log (x * y) ≡ log x + log y) →
  binaryEntropy log ½ ½ ≡ log two
uniformBinaryEntropy log log-mul = trans (e (log ½)) (neg-log½ )
  where
    log1≡0 : log 1ℚ ≡ 0ℚ
    log1≡0 = trans (h (log 1ℚ)) (trans (cong (_+ - log 1ℚ) (sym (log-mul 1ℚ 1ℚ))) (k (log 1ℚ)))
      where
        h : ∀ a → a ≡ (a + a) + - a
        h = solve 1 (λ a → a := (a :+ a) :+ :- a) refl
        k : ∀ a → a + - a ≡ 0ℚ
        k = solve 1 (λ a → a :+ :- a := con 0ℚ) refl
    -- log ½ + log 2 = log (½ · 2) = log 1 = 0.
    sum0 : log ½ + log two ≡ 0ℚ
    sum0 = trans (sym (log-mul ½ two)) log1≡0
    e : ∀ a → - (½ * a + ½ * a) ≡ - a
    e = solve 1 (λ a → :- (con ½ :* a :+ con ½ :* a) := :- a) refl
    neg-log½ : - (log ½) ≡ log two
    neg-log½ = trans (f (log ½) (log two)) (trans (cong (_+ log two) (cong -_ sum0)) (+-identityˡ′ (log two)))
      where
        f : ∀ a b → - a ≡ - (a + b) + b
        f = solve 2 (λ a b → :- a := :- (a :+ b) :+ b) refl
        +-identityˡ′ : ∀ b → - 0ℚ + b ≡ b
        +-identityˡ′ = solve 1 (λ b → :- con 0ℚ :+ b := b) refl

------------------------------------------------------------------------
-- Extended LandauerLaw twins (all 18 remaining declarations of Lean/LandauerLaw.lean).
------------------------------------------------------------------------

open import Agda.Builtin.Nat using (Nat; zero; suc)

data _<ℕ_ : Nat → Nat → Set where
  z<s : ∀ {n} → zero <ℕ suc n
  s<s : ∀ {m n} → m <ℕ n → suc m <ℕ suc n

two-pos : 0 <ℕ 2
two-pos = z<s

record ΣL (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst

record LandauerModel : Set₁ where
  field
    Val       : Set
    zeroV     : Val
    oneV      : Val
    t300V     : Val
    ln2V      : Val
    kBV       : Val
    _⊕_       : Val → Val → Val
    _⊖_       : Val → Val → Val
    _⊗_       : Val → Val → Val
    _⊘_       : Val → Val → Val
    _≤V_      : Val → Val → Set
    _<V_      : Val → Val → Set
    ≤V-refl   : ∀ x → x ≤V x
    lt-to-le  : ∀ {a b} → a <V b → a ≤V b
    lt-le-trans : ∀ {a b c} → a <V b → b ≤V c → a <V c
    subst≤R   : ∀ {a b c} → b ≡ c → a ≤V b → a ≤V c
    subst≤L   : ∀ {a b c} → a ≡ b → a ≤V c → b ≤V c
    sub-zero  : ∀ x → (x ⊖ zeroV) ≡ x
    sub-self  : ∀ x → (x ⊖ x) ≡ zeroV
    div-one   : ∀ x → (x ⊘ oneV) ≡ x
    mul-div-cancel : ∀ T x → zeroV <V T → ((T ⊗ x) ⊘ T) ≡ x
    add-div   : ∀ a b T → zeroV <V T → ((a ⊘ T) ⊕ (b ⊘ T)) ≡ ((a ⊕ b) ⊘ T)
    telescope : ∀ a b c → ((a ⊖ b) ⊕ (b ⊖ c)) ≡ (a ⊖ c)
    add-mono  : ∀ {a b c d} → a ≤V b → c ≤V d → (a ⊕ c) ≤V (b ⊕ d)
    div-nn    : ∀ {a b} → zeroV ≤V a → zeroV <V b → zeroV ≤V (a ⊘ b)
    mul-pos   : ∀ {a b} → zeroV <V a → zeroV <V b → zeroV <V (a ⊗ b)
    le-div-mul : ∀ {a b T} → zeroV <V T → a ≤V (b ⊘ T) → (T ⊗ a) ≤V b
    ln2-pos-ax : zeroV <V ln2V
    ln2-le-one : ln2V ≤V oneV
    kB-pos-ax  : zeroV <V kBV
    one-pos    : zeroV <V oneV
    t300-pos   : zeroV <V t300V

module LandauerFull (M : LandauerModel) where
  open LandauerModel M

  record ProbDist : Set where
    constructor mkPD
    field
      mass : Val → Val
      entropy : Val

  ext-mass : ∀ (p q : ProbDist) → ProbDist.mass p ≡ ProbDist.mass q → ProbDist.mass p ≡ ProbDist.mass q
  ext-mass _ _ h = h

  record HeatBath : Set where
    constructor mkHB
    field
      bathTemp : Val
      bathPos  : zeroV <V bathTemp

  record ErasureProcess : Set where
    constructor mkEP
    field
      bath : HeatBath
      work : Val

  uniformBinaryPD : ProbDist
  uniformBinaryPD = mkPD (λ x → x) ln2V

  diracDistPD : ProbDist
  diracDistPD = mkPD (λ _ → zeroV) zeroV

  diracEntropy-zero : ProbDist.entropy diracDistPD ≡ zeroV
  diracEntropy-zero = refl

  binaryErasureEntropyDrop : (ProbDist.entropy uniformBinaryPD ⊖ ProbDist.entropy diracDistPD) ≡ ln2V
  binaryErasureEntropyDrop = sub-zero ln2V

  -- Predicate 1: eraseSecondLawStep
  eraseSecondLawStep : ErasureProcess → ProbDist → ProbDist → Set
  eraseSecondLawStep proc prior post =
    (ProbDist.entropy prior ⊖ ProbDist.entropy post) ≤V (ErasureProcess.work proc ⊘ HeatBath.bathTemp (ErasureProcess.bath proc))

  -- Predicate 2: eraseSecondLaw
  eraseSecondLaw : ErasureProcess → ProbDist → Set
  eraseSecondLaw proc prior = eraseSecondLawStep proc prior diracDistPD

  -- Predicate 3: physicalSecondLawUniformBinary
  physicalSecondLawUniformBinary : ErasureProcess → Set
  physicalSecondLawUniformBinary proc = eraseSecondLaw proc uniformBinaryPD

  landauerTightErasure : ∀ T → zeroV <V T → ErasureProcess
  landauerTightErasure T hT = mkEP (mkHB T hT) (T ⊗ ln2V)

  SecondLaw-landauerTight : ∀ T (hT : zeroV <V T) → eraseSecondLaw (landauerTightErasure T hT) uniformBinaryPD
  SecondLaw-landauerTight T hT =
    subst≤L (sym binaryErasureEntropyDrop)
      (subst≤R (sym (mul-div-cancel T ln2V hT)) (≤V-refl ln2V))

  secondLaw-satisfiable : ΣL ErasureProcess (λ proc → ΣL ProbDist (λ prior → eraseSecondLaw proc prior))
  secondLaw-satisfiable = landauerTightErasure t300V t300-pos , (uniformBinaryPD , SecondLaw-landauerTight t300V t300-pos)

  secondLaw-sequential-compose :
    ∀ proc1 proc2 prior prior' prior'' →
    HeatBath.bathTemp (ErasureProcess.bath proc1) ≡ HeatBath.bathTemp (ErasureProcess.bath proc2) →
    eraseSecondLawStep proc1 prior prior' →
    eraseSecondLawStep proc2 prior' prior'' →
    eraseSecondLawStep (mkEP (ErasureProcess.bath proc1) (ErasureProcess.work proc1 ⊕ ErasureProcess.work proc2)) prior prior''
  secondLaw-sequential-compose proc1 proc2 prior prior' prior'' hT h1 h2 =
    let h2' = subst≤R (cong (ErasureProcess.work proc2 ⊘_) (sym hT)) h2
        hsum = add-mono h1 h2'
    in subst≤L (telescope (ProbDist.entropy prior) (ProbDist.entropy prior') (ProbDist.entropy prior''))
         (subst≤R (add-div (ErasureProcess.work proc1) (ErasureProcess.work proc2)
                    (HeatBath.bathTemp (ErasureProcess.bath proc1))
                    (HeatBath.bathPos (ErasureProcess.bath proc1))) hsum)

  secondLaw-sequential-compose-corollary :
    ∀ proc1 proc2 prior →
    HeatBath.bathTemp (ErasureProcess.bath proc1) ≡ HeatBath.bathTemp (ErasureProcess.bath proc2) →
    zeroV ≤V ErasureProcess.work proc2 →
    eraseSecondLaw proc1 prior →
    eraseSecondLaw proc2 prior →
    eraseSecondLaw (mkEP (ErasureProcess.bath proc1) (ErasureProcess.work proc1 ⊕ ErasureProcess.work proc2)) prior
  secondLaw-sequential-compose-corollary proc1 proc2 prior hT hw2 h1 _ =
    secondLaw-sequential-compose proc1 proc2 prior diracDistPD diracDistPD hT h1
      (subst≤L (sym (sub-self zeroV))
        (div-nn hw2 (HeatBath.bathPos (ErasureProcess.bath proc2))))

  physicalSecondLaw-landauerTight : ∀ T (hT : zeroV <V T) → physicalSecondLawUniformBinary (landauerTightErasure T hT)
  physicalSecondLaw-landauerTight = SecondLaw-landauerTight

  SecondLaw-unitBathOneWork : physicalSecondLawUniformBinary (mkEP (mkHB oneV one-pos) oneV)
  SecondLaw-unitBathOneWork =
    subst≤L (sym binaryErasureEntropyDrop)
      (subst≤R (sym (div-one oneV)) ln2-le-one)

  log-two-pos : zeroV <V ln2V
  log-two-pos = ln2-pos-ax

  landauerBound-pos : ∀ proc → physicalSecondLawUniformBinary proc → zeroV <V ErasureProcess.work proc
  landauerBound-pos proc hSL =
    let hb = le-div-mul (HeatBath.bathPos (ErasureProcess.bath proc))
               (subst≤L binaryErasureEntropyDrop hSL)
    in lt-le-trans (mul-pos (HeatBath.bathPos (ErasureProcess.bath proc)) ln2-pos-ax) hb

  landauerBound-300K :
    ∀ proc → HeatBath.bathTemp (ErasureProcess.bath proc) ≡ t300V →
    physicalSecondLawUniformBinary proc → (t300V ⊗ ln2V) ≤V ErasureProcess.work proc
  landauerBound-300K proc htemp hSL =
    let hb = le-div-mul (HeatBath.bathPos (ErasureProcess.bath proc))
               (subst≤L binaryErasureEntropyDrop hSL)
    in subst≤L (cong (_⊗ ln2V) htemp) hb

  kB-pos : zeroV <V kBV
  kB-pos = kB-pos-ax

  landauerEnergy-300K-pos : zeroV <V ((kBV ⊗ t300V) ⊗ ln2V)
  landauerEnergy-300K-pos = mul-pos (mul-pos kB-pos-ax t300-pos) ln2-pos-ax
