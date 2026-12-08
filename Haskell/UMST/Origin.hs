-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--ple-with-undecided-guards" @-}
-- |
-- Module      : UMST.Origin
-- Description : Origin / paid-prediction constitution (ORIGIN-L0), LiquidHaskell twin of
--               Lean/Origin.lean, Coq/Origin.v, and Agda/Origin.agda.
--
-- Four orthogonal judgments:
--   1. Genesis / Origin: registered @SenseNow@, @Simulate@ (from a @Grounded@ start), or @Prior@.
--   2. Accurate: post-hoc agreement with the environment (orthogonal to Origin).
--   3. Admissible: @coreAdmissibleQ@ from "UMST.CoreAdmissibleQ".
--   4. Honest spend / dignity: @honestSpendQ@ and @dignityStepQ@ on the device rail only.
--
-- Every theorem below is a LiquidHaskell refinement proof checked SAFE under @liquid-twins@.
module UMST.Origin
  ( ReadReg (..)
  , FieldReg (..)
  , RegisteredPrior (..)
  , EnvContext (..)
  , ForecastInvoice (..)
  , Forecast (..)
  , GroundedWitness (..)
  , OriginWitness (..)
  , lookupRead
  , lookupField
  , lookupPrior
  , lookupRead_empty
  , lookupField_empty
  , lookupPrior_empty
  , isGrounded
  , validOrigin
  , licensedToDispatch
  , invoiceTotal
  , dMaxQ
  , minQ
  , honestSpendQ
  , dignityStepQ
  , origin_empty_of_empty_ctx
  , lucky_not_licensed
  , lucky_cannot_raise_dignity
  , lucky_dignity_step_unchanged
  , origin_invoice_dualLedger_nonneg
  ) where

import UMST.CoreAdmissibleQ (QNum, QState (..), coreAdmissibleQ, ratQ)

-- | Registered sensor reader producing a state value.
{-@ data ReadReg s = ReadReg { readId :: Int, readVal :: s } @-}
data ReadReg s = ReadReg
  { readId  :: Int
  , readVal :: s
  }

-- | Registered evolution field advancing a state over horizon tau.
{-@ data FieldReg s = FieldReg { fieldId :: Int, fieldStep :: s -> QNum -> s } @-}
data FieldReg s = FieldReg
  { fieldId   :: Int
  , fieldStep :: s -> QNum -> s
  }

-- | Registered prior density with declared entropy and typicality slack.
{-@ data RegisteredPrior s = RegisteredPrior { priorId :: Int, priorPdf :: s -> QNum, priorEntropy :: QNum, priorSlack :: QNum } @-}
data RegisteredPrior s = RegisteredPrior
  { priorId      :: Int
  , priorPdf     :: s -> QNum
  , priorEntropy :: QNum
  , priorSlack   :: QNum
  }

-- | Environment registry context of readers, fields, and priors.
{-@ data EnvContext s = EnvContext { ctxReads :: [ReadReg s], ctxFields :: [FieldReg s], ctxPriors :: [RegisteredPrior s] } @-}
data EnvContext s = EnvContext
  { ctxReads  :: [ReadReg s]
  , ctxFields :: [FieldReg s]
  , ctxPriors :: [RegisteredPrior s]
  }

-- | Two-rail forecast invoice: evaluating device (compute_j) vs gated body (material_j).
{-@ data ForecastInvoice = ForecastInvoice { invDevice :: QNum, invBody :: QNum } @-}
data ForecastInvoice = ForecastInvoice
  { invDevice :: QNum
  , invBody   :: QNum
  }

-- | A forecast of state hat at time t + tau carrying its two-rail invoice.
{-@ data Forecast s = Forecast { fcT :: QNum, fcTau :: QNum, fcHat :: s, fcInvoice :: ForecastInvoice } @-}
data Forecast s = Forecast
  { fcT       :: QNum
  , fcTau     :: QNum
  , fcHat     :: s
  , fcInvoice :: ForecastInvoice
  }

-- | Witness for a grounded initial state of simulate: from a registered reader or prior.
data GroundedWitness s
  = GroundedFromSense Int
  | GroundedFromPrior Int s

-- | Witness for registered genesis: exactly three constructors (senseNow, simulate, prior).
data OriginWitness s
  = OriginSenseNow Int
  | OriginSimulate Int (GroundedWitness s) s
  | OriginPrior Int

{-@ reflect lookupRead @-}
lookupRead :: Int -> [ReadReg s] -> Maybe (ReadReg s)
lookupRead _ [] = Nothing
lookupRead rid (r : rs) =
  if readId r == rid then Just r else lookupRead rid rs

{-@ reflect lookupField @-}
lookupField :: Int -> [FieldReg s] -> Maybe (FieldReg s)
lookupField _ [] = Nothing
lookupField mid (f : fs) =
  if fieldId f == mid then Just f else lookupField mid fs

{-@ reflect lookupPrior @-}
lookupPrior :: Int -> [RegisteredPrior s] -> Maybe (RegisteredPrior s)
lookupPrior _ [] = Nothing
lookupPrior pid (p : ps) =
  if priorId p == pid then Just p else lookupPrior pid ps

{-@ lookupRead_empty :: rid:Int -> ctx:{EnvContext s | ctxReads ctx == []}
      -> { lookupRead rid (ctxReads ctx) == Nothing } @-}
lookupRead_empty :: Int -> EnvContext s -> ()
lookupRead_empty _ _ = ()

{-@ lookupField_empty :: mid:Int -> ctx:{EnvContext s | ctxFields ctx == []}
      -> { lookupField mid (ctxFields ctx) == Nothing } @-}
lookupField_empty :: Int -> EnvContext s -> ()
lookupField_empty _ _ = ()

{-@ lookupPrior_empty :: pid:Int -> ctx:{EnvContext s | ctxPriors ctx == []}
      -> { lookupPrior pid (ctxPriors ctx) == Nothing } @-}
lookupPrior_empty :: Int -> EnvContext s -> ()
lookupPrior_empty _ _ = ()

-- | Whether a grounded-start witness resolves in @ctx@ and matches @s0@.
{-@ reflect isGrounded @-}
isGrounded :: Eq s => EnvContext s -> s -> GroundedWitness s -> Bool
isGrounded ctx s0 (GroundedFromSense rid) =
  case lookupRead rid (ctxReads ctx) of
    Nothing -> False
    Just r  -> s0 == readVal r
isGrounded ctx s0 (GroundedFromPrior pid seed) =
  case lookupPrior pid (ctxPriors ctx) of
    Nothing -> False
    Just p  -> s0 == seed && priorPdf p seed > ratQ 0

-- | Whether an origin witness establishes registered genesis of @f@ in @ctx@.
{-@ reflect validOrigin @-}
validOrigin :: Eq s => EnvContext s -> Forecast s -> OriginWitness s -> Bool
validOrigin ctx f (OriginSenseNow rid) =
  case lookupRead rid (ctxReads ctx) of
    Nothing -> False
    Just r  -> fcTau f == ratQ 0 && fcHat f == readVal r
validOrigin ctx f (OriginSimulate mid gw s0) =
  case lookupField mid (ctxFields ctx) of
    Nothing  -> False
    Just fld -> isGrounded ctx s0 gw && fcHat f == fieldStep fld s0 (fcTau f)
validOrigin ctx f (OriginPrior pid) =
  case lookupPrior pid (ctxPriors ctx) of
    Nothing -> False
    Just p  -> priorPdf p (fcHat f) > ratQ 0

-- | Dispatch licence: registered origin AND CoreAdmissible body transition.
{-@ reflect licensedToDispatch @-}
licensedToDispatch :: Eq s => EnvContext s -> Forecast s -> OriginWitness s -> QState -> QState -> Bool
licensedToDispatch ctx f w old new =
  validOrigin ctx f w && coreAdmissibleQ old new

-- | Dual-ledger total of a forecast invoice.
{-@ reflect invoiceTotal @-}
invoiceTotal :: ForecastInvoice -> QNum
invoiceTotal inv = invDevice inv + invBody inv

-- | Upper end of the dignity range [0, dMaxQ] = [0, 10].
{-@ reflect dMaxQ @-}
dMaxQ :: QNum
dMaxQ = ratQ 10

{-@ reflect minQ @-}
minQ :: QNum -> QNum -> QNum
minQ a b = if a <= b then a else b

-- | Honest spend on the device rail: kT_ln2 * delta_mi_bits <= device_j.
{-@ reflect honestSpendQ @-}
honestSpendQ :: QNum -> QNum -> QNum -> Bool
honestSpendQ kT_ln2 deltaMi deviceJ = kT_ln2 * deltaMi <= deviceJ

-- | One-step dignity update: raises only on honest spend, capped at dMaxQ.
{-@ reflect dignityStepQ @-}
dignityStepQ :: QNum -> QNum -> QNum -> QNum -> QNum
dignityStepQ kT_ln2 d deltaMi deviceJ =
  if honestSpendQ kT_ln2 deltaMi deviceJ
    then minQ dMaxQ (d + deltaMi)
    else d

-- | An empty context admits no registered origin witness.
{-@ origin_empty_of_empty_ctx
      :: Eq s
      => ctx:{EnvContext s | ctxReads ctx == [] && ctxFields ctx == [] && ctxPriors ctx == []}
      -> f:Forecast s
      -> w:OriginWitness s
      -> { not (validOrigin ctx f w) } @-}
origin_empty_of_empty_ctx :: Eq s => EnvContext s -> Forecast s -> OriginWitness s -> ()
origin_empty_of_empty_ctx _ _ (OriginSenseNow _)      = ()
origin_empty_of_empty_ctx _ _ (OriginSimulate _ _ _)  = ()
origin_empty_of_empty_ctx _ _ (OriginPrior _)         = ()

-- | A lucky forecast (no registered origin) is never licensed to dispatch matter.
{-@ lucky_not_licensed
      :: Eq s
      => ctx:EnvContext s
      -> f:Forecast s
      -> w:{OriginWitness s | not (validOrigin ctx f w)}
      -> old:QState
      -> new:QState
      -> { not (licensedToDispatch ctx f w old new) } @-}
lucky_not_licensed :: Eq s => EnvContext s -> Forecast s -> OriginWitness s -> QState -> QState -> ()
lucky_not_licensed _ _ _ _ _ = ()

-- | Zero device spend cannot cover a positive Landauer cost.
{-@ lucky_cannot_raise_dignity
      :: deviceJ:{QNum | deviceJ == 0}
      -> deltaMi:{QNum | deltaMi > 0}
      -> kT_ln2:{QNum | kT_ln2 > 0}
      -> { not (honestSpendQ kT_ln2 deltaMi deviceJ) } @-}
lucky_cannot_raise_dignity :: QNum -> QNum -> QNum -> ()
lucky_cannot_raise_dignity _ _ _ = ()

-- | Zero device spend with positive claimed MI leaves dignityStepQ unchanged.
{-@ lucky_dignity_step_unchanged
      :: kT_ln2:{QNum | kT_ln2 > 0}
      -> d:QNum
      -> deltaMi:{QNum | deltaMi > 0}
      -> deviceJ:{QNum | deviceJ == 0}
      -> { dignityStepQ kT_ln2 d deltaMi deviceJ == d } @-}
lucky_dignity_step_unchanged :: QNum -> QNum -> QNum -> QNum -> ()
lucky_dignity_step_unchanged _ _ _ _ = ()

-- | Nonnegative device and body rails give a nonnegative dual-ledger total.
{-@ origin_invoice_dualLedger_nonneg
      :: inv:{ForecastInvoice | invDevice inv >= 0 && invBody inv >= 0}
      -> { invoiceTotal inv >= 0 } @-}
origin_invoice_dualLedger_nonneg :: ForecastInvoice -> ()
origin_invoice_dualLedger_nonneg _ = ()
