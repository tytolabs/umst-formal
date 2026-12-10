-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}
-- |
-- LiquidHaskell twin of all 13 declarations of @Lean/Urge/CountedConsume.lean@
-- (1 predicate + 12 theorems).
module UMST.UrgeCountedConsume
  ( CountedVerdict (..)
  , CountedAdmit (..)
  , CountedRefusal (..)
  , DomainCheck (..)
  , evaluateCountedDomainOperation
  , verifyCountedDomain
  , scanCountingFinalize
  , domainToAdmit
  , applyCountedConsumeMorphism
  , admissibleCountedConsume
  , countedAuthorDomainRefused
  , countedScanOkWhenNotAuthor
  , scanCountingFinalizeEmpty
  , countedFixtureScannerEmittedOk
  , countedFixtureHandFillRefused
  , countedFixtureAuthorDomainRefused
  , countedFixtureApplyMorphismOk
  , countedFixtureAdmitScannedClaimOk
  , countedFixtureScanCountingOk
  , countedFixtureCardinalityMatchesScope
  , admissibleCountedConsumeIntro
  , countedConsumePositiveRefuseNotSilent
  ) where

data CountedVerdict = ScanOk | AuthorDomainRefused | HandFillRefused | Inadmissible
  deriving (Eq)

data CountedRefusal = AuthorDomainNew | HandFilledDomain | RefusalEmptyScan | SecondArgmin
  deriving (Eq)

data CountedAdmit = Admitted | Refused CountedRefusal
  deriving (Eq)

data DomainCheck = DomainOk Int | DomainEmpty | DomainMismatch Int Int
  deriving (Eq)

{-@ reflect evaluateCountedDomainOperation @-}
evaluateCountedDomainOperation :: Bool -> CountedVerdict
evaluateCountedDomainOperation True  = AuthorDomainRefused
evaluateCountedDomainOperation False = ScanOk

{-@ reflect verifyCountedDomain @-}
verifyCountedDomain :: Int -> Int -> DomainCheck
verifyCountedDomain card scopeLen =
  if card == scopeLen then DomainOk card else DomainMismatch card scopeLen

{-@ reflect scanCountingFinalize @-}
scanCountingFinalize :: Int -> DomainCheck
scanCountingFinalize walkLen =
  if walkLen == 0 then DomainEmpty else verifyCountedDomain walkLen walkLen

{-@ reflect domainToAdmit @-}
domainToAdmit :: Int -> Int -> CountedAdmit
domainToAdmit card scopeLen =
  case verifyCountedDomain card scopeLen of
    DomainOk _         -> Admitted
    DomainEmpty        -> Refused RefusalEmptyScan
    DomainMismatch _ _ -> Refused HandFilledDomain

{-@ reflect applyCountedConsumeMorphism @-}
applyCountedConsumeMorphism :: Int -> Int -> Bool -> Bool -> Bool -> Bool -> Bool -> CountedAdmit
applyCountedConsumeMorphism card scopeLen gateOk scanOk excPres excSel authorConstruct =
  if authorConstruct then Refused AuthorDomainNew
  else if not (gateOk && scanOk && excPres) then Refused HandFilledDomain
  else case verifyCountedDomain card scopeLen of
    DomainOk _ -> if not excSel then Refused SecondArgmin else Admitted
    _          -> Refused HandFilledDomain

-- | Predicate 1: Twin of @admissibleCountedConsume@.
{-@ inline admissibleCountedConsume @-}
{-@ admissibleCountedConsume :: gateChecked:{Bool | gateChecked == gateChecked} -> scannerEmitted:Bool -> provenanceOk:Bool -> Bool @-}
admissibleCountedConsume :: Bool -> Bool -> Bool -> Bool
admissibleCountedConsume gateChecked scannerEmitted provenanceOk =
  gateChecked && scannerEmitted && provenanceOk

-- | 1. Twin of @countedAuthorDomainRefused@.
{-@ countedAuthorDomainRefused :: { evaluateCountedDomainOperation True == AuthorDomainRefused } @-}
countedAuthorDomainRefused :: ()
countedAuthorDomainRefused = ()

-- | 2. Twin of @countedScanOkWhenNotAuthor@.
{-@ countedScanOkWhenNotAuthor :: { evaluateCountedDomainOperation False == ScanOk } @-}
countedScanOkWhenNotAuthor :: ()
countedScanOkWhenNotAuthor = ()

-- | 3. Twin of @scanCountingFinalizeEmpty@.
{-@ scanCountingFinalizeEmpty :: { scanCountingFinalize 0 == DomainEmpty } @-}
scanCountingFinalizeEmpty :: ()
scanCountingFinalizeEmpty = ()

-- | 4. Twin of @countedFixtureScannerEmittedOk@.
{-@ countedFixtureScannerEmittedOk :: { verifyCountedDomain 2 2 == DomainOk 2 } @-}
countedFixtureScannerEmittedOk :: ()
countedFixtureScannerEmittedOk = ()

-- | 5. Twin of @countedFixtureHandFillRefused@.
{-@ countedFixtureHandFillRefused :: { domainToAdmit 11809 2 == Refused HandFilledDomain } @-}
countedFixtureHandFillRefused :: ()
countedFixtureHandFillRefused = ()

-- | 6. Twin of @countedFixtureAuthorDomainRefused@.
{-@ countedFixtureAuthorDomainRefused
      :: { applyCountedConsumeMorphism 2 2 True True True True True == Refused AuthorDomainNew }
@-}
countedFixtureAuthorDomainRefused :: ()
countedFixtureAuthorDomainRefused = ()

-- | 7. Twin of @countedFixtureApplyMorphismOk@.
{-@ countedFixtureApplyMorphismOk
      :: { applyCountedConsumeMorphism 2 2 True True True True False == Admitted }
@-}
countedFixtureApplyMorphismOk :: ()
countedFixtureApplyMorphismOk = ()

-- | 8. Twin of @countedFixtureAdmitScannedClaimOk@.
{-@ countedFixtureAdmitScannedClaimOk :: { domainToAdmit 2 2 == Admitted } @-}
countedFixtureAdmitScannedClaimOk :: ()
countedFixtureAdmitScannedClaimOk = ()

-- | 9. Twin of @countedFixtureScanCountingOk@.
{-@ countedFixtureScanCountingOk :: { scanCountingFinalize 2 == DomainOk 2 } @-}
countedFixtureScanCountingOk :: ()
countedFixtureScanCountingOk = ()

-- | 10. Twin of @countedFixtureCardinalityMatchesScope@.
{-@ countedFixtureCardinalityMatchesScope :: { (2 :: Int) == 2 } @-}
countedFixtureCardinalityMatchesScope :: ()
countedFixtureCardinalityMatchesScope = ()

-- | 11. Twin of @admissibleCountedConsume_intro@.
{-@ admissibleCountedConsumeIntro
      :: gateChecked:{Bool | gateChecked}
      -> scannerEmitted:{Bool | scannerEmitted}
      -> provenanceOk:{Bool | provenanceOk}
      -> { admissibleCountedConsume gateChecked scannerEmitted provenanceOk }
@-}
admissibleCountedConsumeIntro :: Bool -> Bool -> Bool -> ()
admissibleCountedConsumeIntro _ _ _ = ()

-- | 12. Twin of @countedConsumePositiveRefuseNotSilent@.
{-@ countedConsumePositiveRefuseNotSilent :: { evaluateCountedDomainOperation True /= ScanOk } @-}
countedConsumePositiveRefuseNotSilent :: ()
countedConsumePositiveRefuseNotSilent = ()
