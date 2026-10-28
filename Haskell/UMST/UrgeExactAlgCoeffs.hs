-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# LANGUAGE CPP #-}
{-# LANGUAGE PackageImports #-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- Twin of Lean/Urge/ExactAlgCoeffs.lean, Coq/UrgeExactAlgCoeffs.v and Agda/UrgeExactAlgCoeffs.agda: an exact rational
-- coefficient slot on the history carrier. A coefficient is admitted only with a non-zero denominator (a zero
-- denominator is a typed refusal), its witness keeps its exact value, attaching it to a carrier sets the carrier's
-- exact-algorithm factor, and a history move is admissible when its gate, denominator and provenance conditions hold.
-- Each theorem is a LiquidHaskell proof (checked when the cabal library liquid-twins builds). The value of a
-- coefficient with a zero denominator is zero, as Lean's rational division gives. The move's three conditions (Props
-- in Lean, Coq and Agda) are carried as their decided values.
module UMST.UrgeExactAlgCoeffs
  ( ExactAlgCoeff (..)
  , CarrierExactAlgCoeffs (..)
  , ExactAlgCoeffWitness (..)
  , ExactAlgCoeffMorphism (..)
  , ExactAlgCoeffsRefusal (..)
  , ExactAlgCoeffsVerdict (..)
  , ExactAlgCoeffAdmissibilityConjunct (..)
  , ExactAlgCoeffsHistoryMove (..)
  , exactAlgCoeffValue
  , exactAlgCoeffDenNonzero
  , exactAlgCoeffToExactAlg
  , attachExactAlgCoeff
  , exactAlgCoeffConjunctAdmits
  , evaluateZeroDenominator
  , witnessFromCarrierCoeffs
  , admitCarrierExactAlg
  , applyExactAlgCoeffMorphism
  , exactAlgFixtureCoeff
  , exactAlgFixtureZeroDen
  , exactAlgFixtureCarrierCoeffs
  , exactAlgFixtureZeroDenCoeffs
  , exactAlgFixtureState
  , exactAlgFixtureCarrier
  , exactAlgFixtureConjunct
  , exactAlgFixtureExactAlg
  , admissibleExactAlgCoeffs
  , exactAlgFixtureAdmitOk
  , exactAlgFixtureZeroDenRefused
  , exactAlgFixtureApplyMorphismOk
  , exactAlgFixtureWitnessPreservesValue
  , exactAlgFixtureAttachPreservesExactAlg
  , exactAlgCoeffZeroDenNotAdmitted
  , admissibleExactAlgCoeffs_intro
  ) where

#ifdef LIQUID_TWINS
import "umst-formal" UMST.Concrete (ThermodynamicState (..))
import "umst-formal" UMST.UrgeAdmitKleisli (HistorySnapshot (..))
#else
import UMST.Concrete (ThermodynamicState (..))
import UMST.UrgeAdmitKleisli (HistorySnapshot (..))
#endif
import UMST.UrgeCarrierProduct
import UMST.Web (rat)

-- | The exact rational coefficient: numerator, denominator and operation tag.
{-@ data ExactAlgCoeff = ExactAlgCoeff {num :: Int, den :: Int, coeffOpTag :: Int} @-}
data ExactAlgCoeff = ExactAlgCoeff {num :: Int, den :: Int, coeffOpTag :: Int}
  deriving (Eq, Show)

-- | Coefficients attached to a history-carrier content id.
{-@ data CarrierExactAlgCoeffs = CarrierExactAlgCoeffs {contentId :: Int, coeff :: ExactAlgCoeff} @-}
data CarrierExactAlgCoeffs = CarrierExactAlgCoeffs {contentId :: Int, coeff :: ExactAlgCoeff}
  deriving (Eq, Show)

-- | The witness a coefficient morphism preserves.
{-@ data ExactAlgCoeffWitness = ExactAlgCoeffWitness {wContentId :: Int, wValue :: Rational, wOpTag :: Int} @-}
data ExactAlgCoeffWitness = ExactAlgCoeffWitness {wContentId :: Int, wValue :: Rational, wOpTag :: Int}
  deriving (Eq, Show)

-- | A coefficient morphism: an admitted carrier slot update.
{-@ data ExactAlgCoeffMorphism = ExactAlgCoeffMorphism
      { morphismFrom :: CarrierExactAlgCoeffs, morphismToCarrier :: HistoryCarrier
      , morphismWitness :: ExactAlgCoeffWitness, excitementSelected :: Bool } @-}
data ExactAlgCoeffMorphism = ExactAlgCoeffMorphism
  { morphismFrom :: CarrierExactAlgCoeffs
  , morphismToCarrier :: HistoryCarrier
  , morphismWitness :: ExactAlgCoeffWitness
  , excitementSelected :: Bool
  }

-- | The typed refusals of the coefficient slot.
data ExactAlgCoeffsRefusal = F64IdentityTheater | ZeroDenominator | ExactAlgAbsent | SecondArgmin | GateRejected Int
  deriving (Eq, Show)

data ExactAlgCoeffsVerdict = Admitted | F64TheaterRefused | ZeroDenRefused | Inadmissible
  deriving (Eq, Show)

-- | The exact value num / den, zero at a zero denominator.
{-@ reflect exactAlgCoeffValue @-}
exactAlgCoeffValue :: ExactAlgCoeff -> Rational
exactAlgCoeffValue c = if den c == 0 then rat 0 else rat (num c) / rat (den c)

{-@ reflect exactAlgCoeffDenNonzero @-}
exactAlgCoeffDenNonzero :: ExactAlgCoeff -> Bool
exactAlgCoeffDenNonzero c = den c /= 0

{-@ reflect exactAlgCoeffToExactAlg @-}
exactAlgCoeffToExactAlg :: ExactAlgCoeff -> ExactAlg
exactAlgCoeffToExactAlg c = ExactAlg (exactAlgCoeffValue c) (coeffOpTag c)

{-@ reflect attachExactAlgCoeff @-}
attachExactAlgCoeff :: HistoryCarrier -> ExactAlgCoeff -> HistoryCarrier
attachExactAlgCoeff carrier c =
  carrierMk (umstProj carrier) (stampProj carrier) (sdfFRepProj carrier) (exactAlgCoeffToExactAlg c) (witnessProj carrier)

{-@ data ExactAlgCoeffAdmissibilityConjunct = ExactAlgCoeffAdmissibilityConjunct
      {gateOk :: Bool, denNonzero :: Bool, excitementPreserves :: Bool} @-}
data ExactAlgCoeffAdmissibilityConjunct = ExactAlgCoeffAdmissibilityConjunct
  {gateOk :: Bool, denNonzero :: Bool, excitementPreserves :: Bool}
  deriving (Eq, Show)

{-@ reflect exactAlgCoeffConjunctAdmits @-}
exactAlgCoeffConjunctAdmits :: ExactAlgCoeffAdmissibilityConjunct -> Bool
exactAlgCoeffConjunctAdmits c = gateOk c && denNonzero c && excitementPreserves c

{-@ reflect evaluateZeroDenominator @-}
evaluateZeroDenominator :: Bool -> ExactAlgCoeffsVerdict
evaluateZeroDenominator isZeroDen = if isZeroDen then ZeroDenRefused else Admitted

{-@ reflect witnessFromCarrierCoeffs @-}
witnessFromCarrierCoeffs :: CarrierExactAlgCoeffs -> ExactAlgCoeffWitness
witnessFromCarrierCoeffs c = ExactAlgCoeffWitness (contentId c) (exactAlgCoeffValue (coeff c)) (coeffOpTag (coeff c))

-- | 'Left' is the admitted coefficients (Lean's Sum.inl), 'Right' the refusal.
{-@ reflect admitCarrierExactAlg @-}
admitCarrierExactAlg :: CarrierExactAlgCoeffs -> Either CarrierExactAlgCoeffs ExactAlgCoeffsRefusal
admitCarrierExactAlg c = if exactAlgCoeffDenNonzero (coeff c) then Left c else Right ZeroDenominator

{-@ reflect applyExactAlgCoeffMorphism @-}
applyExactAlgCoeffMorphism
  :: CarrierExactAlgCoeffs
  -> HistoryCarrier
  -> ExactAlgCoeffAdmissibilityConjunct
  -> Bool
  -> Either ExactAlgCoeffMorphism ExactAlgCoeffsRefusal
applyExactAlgCoeffMorphism coeffs carrier conjunct selected =
  if not (exactAlgCoeffConjunctAdmits conjunct)
    then Right (GateRejected 0)
    else case admitCarrierExactAlg coeffs of
      Right r -> Right r
      Left a ->
        if not selected
          then Right ExactAlgAbsent
          else Left (ExactAlgCoeffMorphism a (attachExactAlgCoeff carrier (coeff a)) (witnessFromCarrierCoeffs a) selected)

{-@ reflect exactAlgFixtureCoeff @-}
exactAlgFixtureCoeff :: ExactAlgCoeff
exactAlgFixtureCoeff = ExactAlgCoeff 3 2 1

{-@ reflect exactAlgFixtureZeroDen @-}
exactAlgFixtureZeroDen :: ExactAlgCoeff
exactAlgFixtureZeroDen = ExactAlgCoeff 1 0 0

{-@ reflect exactAlgFixtureCarrierCoeffs @-}
exactAlgFixtureCarrierCoeffs :: CarrierExactAlgCoeffs
exactAlgFixtureCarrierCoeffs = CarrierExactAlgCoeffs 1 exactAlgFixtureCoeff

{-@ reflect exactAlgFixtureZeroDenCoeffs @-}
exactAlgFixtureZeroDenCoeffs :: CarrierExactAlgCoeffs
exactAlgFixtureZeroDenCoeffs = CarrierExactAlgCoeffs 1 exactAlgFixtureZeroDen

-- | The fixture state ⟨2400, 0, 0, 0⟩ of Lean; the Haskell gate state carries a fifth leg, the maximum strength, which
-- the fixture sets to its strength.
exactAlgFixtureState :: ThermodynamicState
exactAlgFixtureState = ThermodynamicState 2400 0 0 0 0

{-@ reflect exactAlgFixtureExactAlg @-}
exactAlgFixtureExactAlg :: ExactAlg
exactAlgFixtureExactAlg = exactAlgCoeffToExactAlg exactAlgFixtureCoeff

exactAlgFixtureCarrier :: HistoryCarrier
exactAlgFixtureCarrier =
  carrierMk (HistorySnapshot 1 exactAlgFixtureState) (wallOnlyStamp 42) (SdfFRep 5381 1) exactAlgFixtureExactAlg satisfiedWitness

{-@ reflect exactAlgFixtureConjunct @-}
exactAlgFixtureConjunct :: ExactAlgCoeffAdmissibilityConjunct
exactAlgFixtureConjunct = ExactAlgCoeffAdmissibilityConjunct True True True

{-@ exactAlgFixtureAdmitOk :: { admitCarrierExactAlg exactAlgFixtureCarrierCoeffs == Left exactAlgFixtureCarrierCoeffs } @-}
exactAlgFixtureAdmitOk :: ()
exactAlgFixtureAdmitOk = ()

{-@ exactAlgFixtureZeroDenRefused :: { admitCarrierExactAlg exactAlgFixtureZeroDenCoeffs == Right ZeroDenominator } @-}
exactAlgFixtureZeroDenRefused :: ()
exactAlgFixtureZeroDenRefused = ()

-- | The fixture morphism is admitted, at every carrier (Lean's fixture carrier among them).
{-@ exactAlgFixtureApplyMorphismOk
      :: carrier:HistoryCarrier
      -> { applyExactAlgCoeffMorphism exactAlgFixtureCarrierCoeffs carrier exactAlgFixtureConjunct True
             == Left (ExactAlgCoeffMorphism exactAlgFixtureCarrierCoeffs (attachExactAlgCoeff carrier exactAlgFixtureCoeff)
                        (witnessFromCarrierCoeffs exactAlgFixtureCarrierCoeffs) True) } @-}
exactAlgFixtureApplyMorphismOk :: HistoryCarrier -> ()
exactAlgFixtureApplyMorphismOk _ = ()

{-@ exactAlgFixtureWitnessPreservesValue
      :: { wValue (witnessFromCarrierCoeffs exactAlgFixtureCarrierCoeffs) == exactAlgCoeffValue exactAlgFixtureCoeff } @-}
exactAlgFixtureWitnessPreservesValue :: ()
exactAlgFixtureWitnessPreservesValue = ()

-- | Attaching the fixture coefficient sets the exact-algorithm factor, at every carrier.
{-@ exactAlgFixtureAttachPreservesExactAlg
      :: carrier:HistoryCarrier -> { exactAlgProj (attachExactAlgCoeff carrier exactAlgFixtureCoeff) == exactAlgFixtureExactAlg } @-}
exactAlgFixtureAttachPreservesExactAlg :: HistoryCarrier -> ()
exactAlgFixtureAttachPreservesExactAlg _ = ()

{-@ exactAlgCoeffZeroDenNotAdmitted :: { evaluateZeroDenominator True /= Admitted } @-}
exactAlgCoeffZeroDenNotAdmitted :: ()
exactAlgCoeffZeroDenNotAdmitted = ()

-- | A history move of the coefficient slot and its three admission conditions.
{-@ data ExactAlgCoeffsHistoryMove = ExactAlgCoeffsHistoryMove
      { prior :: ThermodynamicState, post :: ThermodynamicState
      , gateChecked :: Bool, moveDenNonzero :: Bool, provenanceOk :: Bool } @-}
data ExactAlgCoeffsHistoryMove = ExactAlgCoeffsHistoryMove
  { prior :: ThermodynamicState
  , post :: ThermodynamicState
  , gateChecked :: Bool
  , moveDenNonzero :: Bool
  , provenanceOk :: Bool
  }

{-@ reflect admissibleExactAlgCoeffs @-}
admissibleExactAlgCoeffs :: ExactAlgCoeffsHistoryMove -> Bool
admissibleExactAlgCoeffs h = gateChecked h && moveDenNonzero h && provenanceOk h

{-@ admissibleExactAlgCoeffs_intro
      :: h:ExactAlgCoeffsHistoryMove -> {_:() | gateChecked h} -> {_:() | moveDenNonzero h} -> {_:() | provenanceOk h}
      -> { admissibleExactAlgCoeffs h } @-}
admissibleExactAlgCoeffs_intro :: ExactAlgCoeffsHistoryMove -> () -> () -> () -> ()
admissibleExactAlgCoeffs_intro _ _ _ _ = ()
