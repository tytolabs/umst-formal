-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- UMST-Formal: Origin.agda — Origin / paid-prediction constitution (ORIGIN-L0).
--
-- Twin of Lean/Origin.lean, Coq/Origin.v, and Haskell/UMST/Origin.hs.
-- Four orthogonal judgments: Origin (senseNow / simulate / prior),
-- Accurate, CoreAdmissible, and HonestSpend (Dignity on device rail).
-- Zero unproved obligations.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Origin where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer using (+_)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Rational as ℚ using (ℚ; _≤_; _<_; _+_; _*_; _/_; 0ℚ; positive)
open import Data.Rational.Properties as ℚP
  using (_≤?_; <-irrefl; <-≤-trans; ≤-<-trans; *-monoˡ-<-pos; *-zeroˡ; +-mono-≤)
open import Data.String as String using (String)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)
open import Relation.Nullary using (¬_; yes; no)

open import Core.Gate using (ThermodynamicSystem; CoreAdmissible)
open import Dignity using (HonestSpend; dignity-step)

-- Registered sensor reader.
record ReadReg (S : Set) : Set where
  field
    read-id : String
    read-fn : ⊤ → S

-- Registered evolution field over horizon τ ∈ ℚ.
record FieldReg (S : Set) : Set where
  field
    field-id   : String
    field-step : S → ℚ → S

-- Registered prior density over ℚ.
record RegisteredPrior (S : Set) : Set where
  field
    prior-id      : String
    prior-pdf     : S → ℚ
    prior-entropy : ℚ
    prior-slack   : ℚ

-- Environment registry context of readers, fields, and priors.
record EnvContext (S : Set) : Set where
  field
    ctx-reads  : List (ReadReg S)
    ctx-fields : List (FieldReg S)
    ctx-priors : List (RegisteredPrior S)

open ReadReg
open FieldReg
open RegisteredPrior
open EnvContext

find-by-id : {A : Set} → (A → String) → String → List A → Maybe A
find-by-id _ _ [] = nothing
find-by-id key target (x ∷ xs) with key x String.≟ target
... | yes _ = just x
... | no  _ = find-by-id key target xs

lookup-read : {S : Set} → EnvContext S → String → Maybe (ReadReg S)
lookup-read ctx rid = find-by-id read-id rid (ctx-reads ctx)

lookup-field : {S : Set} → EnvContext S → String → Maybe (FieldReg S)
lookup-field ctx mid = find-by-id field-id mid (ctx-fields ctx)

lookup-prior : {S : Set} → EnvContext S → String → Maybe (RegisteredPrior S)
lookup-prior ctx pid = find-by-id prior-id pid (ctx-priors ctx)

lookup-read-empty : {S : Set} (ctx : EnvContext S) (rid : String) →
  ctx-reads ctx ≡ [] → lookup-read ctx rid ≡ nothing
lookup-read-empty ctx rid hr rewrite hr = refl

lookup-field-empty : {S : Set} (ctx : EnvContext S) (mid : String) →
  ctx-fields ctx ≡ [] → lookup-field ctx mid ≡ nothing
lookup-field-empty ctx mid hf rewrite hf = refl

lookup-prior-empty : {S : Set} (ctx : EnvContext S) (pid : String) →
  ctx-priors ctx ≡ [] → lookup-prior ctx pid ≡ nothing
lookup-prior-empty ctx pid hp rewrite hp = refl

-- Two-rail forecast invoice: evaluating device vs gated body.
record ForecastInvoice : Set where
  field
    inv-device : ℚ
    inv-body   : ℚ

open ForecastInvoice

invoice-total : ForecastInvoice → ℚ
invoice-total inv = inv-device inv + inv-body inv

-- A forecast of state hat at time t + τ carrying its two-rail invoice.
record Forecast (S : Set) : Set where
  field
    fc-t       : ℚ
    fc-tau     : ℚ
    fc-hat     : S
    fc-invoice : ForecastInvoice

open Forecast

-- Grounded initial state for simulate: from a registered reader or prior.
data Grounded {S : Set} (ctx : EnvContext S) : S → Set where
  grounded-from-sense :
    (rid : String) (r : ReadReg S) →
    lookup-read ctx rid ≡ just r →
    Grounded ctx (read-fn r tt)
  grounded-from-prior :
    (pid : String) (p : RegisteredPrior S) (seed : S) →
    lookup-prior ctx pid ≡ just p →
    0ℚ < prior-pdf p seed →
    Grounded ctx seed

-- Registered genesis of a forecast: exactly three constructors.
data Origin {S : Set} (ctx : EnvContext S) (f : Forecast S) : Set where
  origin-sense-now :
    (rid : String) (r : ReadReg S) →
    lookup-read ctx rid ≡ just r →
    fc-tau f ≡ 0ℚ →
    fc-hat f ≡ read-fn r tt →
    Origin ctx f
  origin-simulate :
    (mid : String) (fld : FieldReg S) (s0 : S) →
    Grounded ctx s0 →
    lookup-field ctx mid ≡ just fld →
    fc-hat f ≡ field-step fld s0 (fc-tau f) →
    Origin ctx f
  origin-prior :
    (pid : String) (p : RegisteredPrior S) →
    lookup-prior ctx pid ≡ just p →
    0ℚ < prior-pdf p (fc-hat f) →
    Origin ctx f

HasRegisteredOrigin : {S : Set} → EnvContext S → Forecast S → Set
HasRegisteredOrigin ctx f = Origin ctx f

Accurate : {S : Set} → (ℚ → S) → Forecast S → Set
Accurate env f = fc-hat f ≡ env (fc-t f + fc-tau f)

-- Dispatch licence: registered origin AND CoreAdmissible body transition.
LicensedToDispatch : {S : Set} → ThermodynamicSystem S →
  EnvContext S → Forecast S → S → S → Set
LicensedToDispatch sys ctx f old new =
  HasRegisteredOrigin ctx f × CoreAdmissible sys old new

-- A lucky hit: accurate, zero device spend, and no registered origin.
Lucky : {S : Set} → EnvContext S → (ℚ → S) → Forecast S → Set
Lucky ctx env f =
  Accurate env f × (inv-device (fc-invoice f) ≡ 0ℚ) × (¬ HasRegisteredOrigin ctx f)

-- An empty context admits no registered origin.
origin-empty-of-empty-ctx : {S : Set} (ctx : EnvContext S) (f : Forecast S) →
  (ctx-reads ctx ≡ []) × (ctx-fields ctx ≡ []) × (ctx-priors ctx ≡ []) →
  ¬ HasRegisteredOrigin ctx f
origin-empty-of-empty-ctx ctx f (hr , hf , hp) (origin-sense-now rid r hl _ _)
  with lookup-read-empty ctx rid hr
... | hnone rewrite hnone with hl
...   | ()
origin-empty-of-empty-ctx ctx f (hr , hf , hp) (origin-simulate mid fld s0 _ hl _)
  with lookup-field-empty ctx mid hf
... | hnone rewrite hnone with hl
...   | ()
origin-empty-of-empty-ctx ctx f (hr , hf , hp) (origin-prior pid p hl _)
  with lookup-prior-empty ctx pid hp
... | hnone rewrite hnone with hl
...   | ()

-- A lucky forecast is never licensed to dispatch matter.
lucky-not-licensed : {S : Set} (sys : ThermodynamicSystem S)
  (ctx : EnvContext S) (env : ℚ → S) (f : Forecast S) (old new : S) →
  Lucky ctx env f → ¬ LicensedToDispatch sys ctx f old new
lucky-not-licensed _ _ _ _ _ _ (_ , _ , hno) (horig , _) = hno horig

-- Positive product of positive rationals.
private
  mul-pos : ∀ {a b : ℚ} → 0ℚ < a → 0ℚ < b → 0ℚ < a * b
  mul-pos {a} {b} ha hb =
    subst (_< a * b) (*-zeroˡ b) (*-monoˡ-<-pos b {{positive hb}} ha)

-- Rational arithmetic form: zero device spend cannot cover a positive Landauer cost.
lucky-cannot-raise-dignity : (device-j delta-mi-bits kT-ln2 : ℚ) →
  device-j ≡ 0ℚ →
  0ℚ < kT-ln2 →
  0ℚ < delta-mi-bits →
  ¬ HonestSpend kT-ln2 delta-mi-bits device-j
lucky-cannot-raise-dignity device-j delta-mi-bits kT-ln2 hdev hkT hbits hle
  rewrite hdev =
  <-irrefl refl (<-≤-trans (mul-pos hkT hbits) hle)

-- Bridge to Dignity.dignity-step: zero device spend with positive claimed MI leaves dignity unchanged.
lucky-dignity-step-unchanged : (bitEnergy d delta-mi-bits device-j : ℚ) →
  device-j ≡ 0ℚ →
  0ℚ < bitEnergy →
  0ℚ < delta-mi-bits →
  dignity-step bitEnergy d delta-mi-bits device-j ≡ d
lucky-dignity-step-unchanged bitEnergy d delta-mi-bits device-j hdev hkT hbits
  with bitEnergy * delta-mi-bits ≤? device-j
... | yes hle = ⊥-elim (lucky-cannot-raise-dignity device-j delta-mi-bits bitEnergy hdev hkT hbits hle)
... | no  _   = refl

-- Nonnegative device and body rails give a nonnegative dual-ledger total.
origin-invoice-dual-ledger-nonneg : (inv : ForecastInvoice) →
  0ℚ ≤ inv-device inv →
  0ℚ ≤ inv-body inv →
  0ℚ ≤ invoice-total inv
origin-invoice-dual-ledger-nonneg inv hd hb =
  +-mono-≤ hd hb
