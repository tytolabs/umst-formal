-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- A prediction-then-observation turn of the learning loop as a measureFeedback instance of the one predicate;
-- twin of Lean/PredictionFeedback.lean, Coq/PredictionFeedback.v and Agda/PredictionFeedback.agda, on exact
-- rationals (the mutual information in nats carried as data, as in Agda). test/PredictionFeedbackProps.hs decides
-- the statements on random turns.
module PredictionFeedback
  ( Turn (..)
  , turnAdmissible
  , against
  , gatedError
  , summary_admitted_receipts
  , receipts_refused_summary
  ) where

import Data.Ratio (Ratio)

{-@ embed Ratio * as real @-}

-- | One turn: extracted work, free-energy change, k_B T of the bath, and the information between prediction and
-- outcome.
data Turn = Turn { turnWork :: Rational, turnDeltaF :: Rational, turnKBT :: Rational, turnInfo :: Rational }
  deriving (Eq, Show)

{-@ data Turn = Turn { turnWork :: Rational, turnDeltaF :: Rational, turnKBT :: Rational, turnInfo :: Rational } @-}

-- | The Sagawa–Ueda inequality of the measureFeedback case: W_ext <= -dF + k_B T I.
{-@ reflect turnAdmissible @-}
turnAdmissible :: Turn -> Bool
turnAdmissible t = turnWork t <= negate (turnDeltaF t) + turnKBT t * turnInfo t

-- | The same turn judged against another information (the receipts', or a summary's).
{-@ reflect against @-}
against :: Turn -> Rational -> Turn
against t i = t { turnInfo = i }

-- | The error of a choice from the outcome.
gatedError :: Rational -> Rational -> Rational
gatedError choice outcome = abs (choice - outcome)


-- | Data-processing corollary (LiquidHaskell proof; twin of Lean summary_admitted_receipts over the rationals): at a
-- nonnegative k_B T, a summary carrying no more information than the receipts admits only works the receipts admit.
{-@ summary_admitted_receipts :: t:Turn -> iSummary:Rational -> iReceipts:Rational
      -> { 0 <= turnKBT t && iSummary <= iReceipts && turnAdmissible (against t iSummary)
           => turnAdmissible (against t iReceipts) } @-}
summary_admitted_receipts :: Turn -> Ratio Integer -> Ratio Integer -> ()
summary_admitted_receipts (Turn _ _ _ _) _ _ = ()

-- | The contrapositive (twin of Lean receipts_refused_summary): a work the receipts refuse, the summary refuses.
{-@ receipts_refused_summary :: t:Turn -> iSummary:Rational -> iReceipts:Rational
      -> { 0 <= turnKBT t && iSummary <= iReceipts && not (turnAdmissible (against t iReceipts))
           => not (turnAdmissible (against t iSummary)) } @-}
receipts_refused_summary :: Turn -> Ratio Integer -> Ratio Integer -> ()
receipts_refused_summary t iS iR = summary_admitted_receipts t iS iR
