-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# LANGUAGE CPP #-}
{-# LANGUAGE PackageImports #-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- Twin of Lean/Urge/CompactionAsArrow.lean, Coq/UrgeCompactionAsArrow.v and
-- Agda/UrgeCompactionAsArrow.agda: Landauer compaction as a composite Excitement
-- arrow paying MI and retaining its derivation chain. Checked SAFE by LiquidHaskell.
module UMST.UrgeCompactionAsArrow
  ( DerivationChainWitness (..)
  , retainsChain
  , retainsChainBool
  , retainsChainBool_true_iff
  , MiPaymentWitness (..)
  , miPaid
  , miPaidBool
  , miPaidBool_true_iff
  , CompactionArrow (..)
  , CompactionVerdict (..)
  , CompactionAsArrowRefuse (..)
  , CompactionArrowResult (..)
  , CompactionRefuseResult (..)
  , CompactionAttempt (..)
  , compactionArrowFromChain
  , evaluateCompactionAttempt
  , evaluateCompactionAttemptRefuse
  , evaluateCompactionAttemptRefuse_agrees
  , miPaymentFromLandauerBits
  , landauerBridgeMiPaidWhenNonzero
  , kleisliStepCompose
  , compactionComposeAssocInherited
  , fixtureMiPaid
  , fixtureWitness
  , fixtureAdmissible
  , fixtureDeleteOldCommits
  , fixtureMiUnpaid
  , fixtureAdmissibleAccept
  , fixtureDeleteOldCommitsReject
  , fixtureMiUnpaidReject
  , fixtureArrowFromChainOk
  , fixtureArrowFromEmptyChainRefused
  , fixtureChainTwo
  , fixtureEmptyChain
  , positiveRefuseNotSilent
  , deleteOldCommitsRefused
  ) where

{-@ data DerivationChainWitness = DerivationChainWitness { derivationChain :: [Int] } @-}
data DerivationChainWitness = DerivationChainWitness { derivationChain :: [Int] }
  deriving (Eq, Show)

{-@ reflect retainsChain @-}
retainsChain :: DerivationChainWitness -> Bool
retainsChain (DerivationChainWitness []) = False
retainsChain (DerivationChainWitness (_ : _)) = True

{-@ reflect retainsChainBool @-}
retainsChainBool :: DerivationChainWitness -> Bool
retainsChainBool (DerivationChainWitness []) = False
retainsChainBool (DerivationChainWitness (_ : _)) = True

{-@ retainsChainBool_true_iff :: w:DerivationChainWitness -> { retainsChainBool w <=> retainsChain w } @-}
retainsChainBool_true_iff :: DerivationChainWitness -> ()
retainsChainBool_true_iff (DerivationChainWitness []) = ()
retainsChainBool_true_iff (DerivationChainWitness (_ : _)) = ()

{-@ data MiPaymentWitness = MiPaymentWitness { miRequiredBits :: Int, miPaidBits :: Int } @-}
data MiPaymentWitness = MiPaymentWitness { miRequiredBits :: Int, miPaidBits :: Int }
  deriving (Eq, Show)

{-@ reflect miPaid @-}
miPaid :: MiPaymentWitness -> Bool
miPaid m = 0 < miPaidBits m && miRequiredBits m <= miPaidBits m

{-@ reflect miPaidBool @-}
miPaidBool :: MiPaymentWitness -> Bool
miPaidBool m = miPaidBits m > 0 && miRequiredBits m <= miPaidBits m

{-@ miPaidBool_true_iff :: m:MiPaymentWitness -> { miPaidBool m <=> miPaid m } @-}
miPaidBool_true_iff :: MiPaymentWitness -> ()
miPaidBool_true_iff _ = ()

{-@ data CompactionArrow = CompactionArrow
      { compositeId :: Int, compositeWitness :: DerivationChainWitness
      , compositeSourceCommit :: Int, compositeExcitementSelected :: Bool } @-}
data CompactionArrow = CompactionArrow
  { compositeId :: Int
  , compositeWitness :: DerivationChainWitness
  , compositeSourceCommit :: Int
  , compositeExcitementSelected :: Bool
  }
  deriving (Eq, Show)

data CompactionVerdict = Accept | Reject
  deriving (Eq, Show)

data CompactionAsArrowRefuse
  = DeleteOldCommitsTheater
  | MiUnpaid
  | SecondArgmin
  | MissingDerivationWitness
  deriving (Eq, Show)

data CompactionArrowResult
  = ArrowOk CompactionArrow
  | ArrowRefused CompactionAsArrowRefuse
  deriving (Eq, Show)

data CompactionRefuseResult
  = VerdictOk CompactionVerdict
  | VerdictRefused CompactionAsArrowRefuse
  deriving (Eq, Show)

{-@ data CompactionAttempt = CompactionAttempt
      { attemptDeleteOldCommits :: Bool, attemptMi :: MiPaymentWitness
      , attemptWitness :: Maybe DerivationChainWitness
      , attemptProvenanceIntact :: Bool, attemptExcitementSelected :: Bool } @-}
data CompactionAttempt = CompactionAttempt
  { attemptDeleteOldCommits :: Bool
  , attemptMi :: MiPaymentWitness
  , attemptWitness :: Maybe DerivationChainWitness
  , attemptProvenanceIntact :: Bool
  , attemptExcitementSelected :: Bool
  }
  deriving (Eq, Show)

{-@ reflect compactionArrowFromChain @-}
compactionArrowFromChain :: Int -> [Int] -> Int -> Bool -> CompactionArrowResult
compactionArrowFromChain _ [] _ _ = ArrowRefused MissingDerivationWitness
compactionArrowFromChain cid (x : xs) src exc =
  ArrowOk (CompactionArrow cid (DerivationChainWitness (x : xs)) src exc)

{-@ reflect evaluateCompactionAttempt @-}
evaluateCompactionAttempt :: CompactionAttempt -> CompactionVerdict
evaluateCompactionAttempt a =
  if attemptDeleteOldCommits a then Reject
  else if not (miPaidBool (attemptMi a)) then Reject
  else case attemptWitness a of
    Nothing -> Reject
    Just w ->
      if retainsChainBool w then
        if attemptProvenanceIntact a then
          if attemptExcitementSelected a then Accept else Reject
        else Reject
      else Reject

{-@ reflect evaluateCompactionAttemptRefuse @-}
evaluateCompactionAttemptRefuse :: CompactionAttempt -> CompactionRefuseResult
evaluateCompactionAttemptRefuse a =
  if attemptDeleteOldCommits a then VerdictRefused DeleteOldCommitsTheater
  else if not (miPaidBool (attemptMi a)) then VerdictRefused MiUnpaid
  else case attemptWitness a of
    Nothing -> VerdictRefused MissingDerivationWitness
    Just w ->
      if retainsChainBool w then
        if attemptProvenanceIntact a then
          if attemptExcitementSelected a then VerdictOk Accept
          else VerdictRefused MissingDerivationWitness
        else VerdictRefused MissingDerivationWitness
      else VerdictRefused MissingDerivationWitness

{-@ evaluateCompactionAttemptRefuse_agrees :: a:CompactionAttempt
      -> { (evaluateCompactionAttemptRefuse a == VerdictOk Accept => evaluateCompactionAttempt a == Accept)
           && (evaluateCompactionAttemptRefuse a /= VerdictOk Accept => evaluateCompactionAttempt a == Reject) } @-}
evaluateCompactionAttemptRefuse_agrees :: CompactionAttempt -> ()
evaluateCompactionAttemptRefuse_agrees a =
  if attemptDeleteOldCommits a then ()
  else if not (miPaidBool (attemptMi a)) then ()
  else case attemptWitness a of
    Nothing -> ()
    Just w ->
      if retainsChainBool w then
        if attemptProvenanceIntact a then
          if attemptExcitementSelected a then () else ()
        else ()
      else ()

{-@ reflect miPaymentFromLandauerBits @-}
miPaymentFromLandauerBits :: Int -> MiPaymentWitness
miPaymentFromLandauerBits n = MiPaymentWitness n n

{-@ landauerBridgeMiPaidWhenNonzero :: n:{Int | 0 < n} -> { miPaidBool (miPaymentFromLandauerBits n) } @-}
landauerBridgeMiPaidWhenNonzero :: Int -> ()
landauerBridgeMiPaidWhenNonzero _ = ()

-- | Kleisli composition on state arrows (Maybe-returning); associative pointwise.
{-@ reflect kleisliStepCompose @-}
kleisliStepCompose :: (Int -> Maybe Int) -> (Int -> Maybe Int) -> Int -> Maybe Int
kleisliStepCompose f g s = case f s of
  Nothing -> Nothing
  Just s' -> g s'

{-@ compactionComposeAssocInherited
      :: f:(Int -> Maybe Int) -> g:(Int -> Maybe Int) -> h:(Int -> Maybe Int) -> s:Int
      -> { kleisliStepCompose (kleisliStepCompose f g) h s == kleisliStepCompose f (kleisliStepCompose g h) s } @-}
compactionComposeAssocInherited :: (Int -> Maybe Int) -> (Int -> Maybe Int) -> (Int -> Maybe Int) -> Int -> ()
compactionComposeAssocInherited f g _ s = case f s of
  Nothing -> ()
  Just s' -> case g s' of
    Nothing -> ()
    Just _ -> ()

{-@ reflect fixtureMiPaid @-}
fixtureMiPaid :: MiPaymentWitness
fixtureMiPaid = MiPaymentWitness 2 4

{-@ reflect fixtureWitness @-}
fixtureWitness :: DerivationChainWitness
fixtureWitness = DerivationChainWitness [1, 2, 3]

{-@ reflect fixtureAdmissible @-}
fixtureAdmissible :: CompactionAttempt
fixtureAdmissible = CompactionAttempt False fixtureMiPaid (Just fixtureWitness) True True

{-@ reflect fixtureDeleteOldCommits @-}
fixtureDeleteOldCommits :: CompactionAttempt
fixtureDeleteOldCommits = CompactionAttempt True fixtureMiPaid (Just fixtureWitness) True True

{-@ reflect fixtureMiUnpaid @-}
fixtureMiUnpaid :: CompactionAttempt
fixtureMiUnpaid = CompactionAttempt False (MiPaymentWitness 2 0) (Just fixtureWitness) True True

{-@ fixtureAdmissibleAccept :: { evaluateCompactionAttempt fixtureAdmissible == Accept } @-}
fixtureAdmissibleAccept :: ()
fixtureAdmissibleAccept = ()

{-@ fixtureDeleteOldCommitsReject :: { evaluateCompactionAttempt fixtureDeleteOldCommits == Reject } @-}
fixtureDeleteOldCommitsReject :: ()
fixtureDeleteOldCommitsReject = ()

{-@ fixtureMiUnpaidReject :: { evaluateCompactionAttempt fixtureMiUnpaid == Reject } @-}
fixtureMiUnpaidReject :: ()
fixtureMiUnpaidReject = ()

{-@ reflect fixtureChainTwo @-}
fixtureChainTwo :: [Int]
fixtureChainTwo = [1, 2]

{-@ reflect fixtureEmptyChain @-}
fixtureEmptyChain :: [Int]
fixtureEmptyChain = []

{-@ fixtureArrowFromChainOk :: { compactionArrowFromChain 42 fixtureChainTwo 7 True == ArrowOk (CompactionArrow 42 (DerivationChainWitness fixtureChainTwo) 7 True) } @-}
fixtureArrowFromChainOk :: ()
fixtureArrowFromChainOk = ()

{-@ fixtureArrowFromEmptyChainRefused :: { compactionArrowFromChain 1 fixtureEmptyChain 0 True == ArrowRefused MissingDerivationWitness } @-}
fixtureArrowFromEmptyChainRefused :: ()
fixtureArrowFromEmptyChainRefused = ()

{-@ positiveRefuseNotSilent :: { evaluateCompactionAttempt fixtureDeleteOldCommits /= Accept } @-}
positiveRefuseNotSilent :: ()
positiveRefuseNotSilent = ()

{-@ deleteOldCommitsRefused :: a:{CompactionAttempt | attemptDeleteOldCommits a}
      -> { evaluateCompactionAttemptRefuse a == VerdictRefused DeleteOldCommitsTheater } @-}
deleteOldCommitsRefused :: CompactionAttempt -> ()
deleteOldCommitsRefused _ = ()
