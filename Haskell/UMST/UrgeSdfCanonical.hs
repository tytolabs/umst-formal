-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- Twin of Lean/Urge/SdfCanonical.lean, Coq/UrgeSdfCanonical.v and Agda/UrgeSdfCanonical.agda: a history action's
-- behaviour is its canonical SDF bytes; byte-equal canonical SDFs are behaviour-equivalent; a history identity pair is
-- admitted only when both actions are canonicalized, their SDFs equal and their content ids agree, each other case a
-- typed refusal (an alias without canonicalization, an invented equivalence, a mismatch). Each theorem is a
-- LiquidHaskell proof (checked when the cabal library liquid-twins builds); Lean's natural numbers are Ints, and
-- Lean's BehaviorEquiv (a Prop) is its decided value.
module UMST.UrgeSdfCanonical
  ( HistoryAction (..)
  , HistoryIdentity (..)
  , SdfCanonicalWitness (..)
  , SdfCanonicalMorphism (..)
  , BehaviorEquivVerdict (..)
  , SdfCanonicalRefusal (..)
  , SdfCanonicalVerdict (..)
  , SdfCanonicalAdmissibilityConjunct (..)
  , canonicalSdf
  , historyContentId
  , canonicalSdfBeq
  , behaviorEquiv
  , sdfCanonical
  , sdfCanonicalConjunctAdmits
  , evaluateAliasWithoutCanonicalization
  , evaluateInventedEquivWithoutCanonical
  , witnessFromHistoryIdentity
  , sdfCanonicalTheorem
  , admitHistoryIdentityStep
  , admitHistoryIdentity
  , applySdfCanonicalMorphism
  , sdfCanonicalFixtureBytes
  , sdfCanonicalFixtureContentId
  , sdfCanonicalFixtureAction
  , sdfCanonicalFixtureIdentity
  , sdfCanonicalFixtureIdentitySame
  , sdfCanonicalFixtureConjunct
  , sdfCanonicalAliasRefused
  , sdfCanonicalAdmittedWhenNotAlias
  , sdfCanonicalInventedEquivRefused
  , sdfCanonicalFixtureCanonicalSdfId
  , sdfCanonicalFixtureByteEqualAdmitted
  , sdfCanonicalFixtureApplyMorphismOk
  , sdfCanonicalFixtureWitnessPreservesBytes
  , sdfCanonicalTheoremTautology
  , sdfCanonicalNamedIdentityTautology
  , sdfCanonicalAliasNotAdmitted
  , sdfCanonicalPositiveRefuseNotSilent
  , sdfCanonical_namedOnHistoryIdentity
  ) where

{-@ data HistoryAction = HistoryAction {bytes :: String, canonicalized :: Bool, actionContentId :: Int} @-}
data HistoryAction = HistoryAction {bytes :: String, canonicalized :: Bool, actionContentId :: Int}
  deriving (Eq, Show)

{-@ data HistoryIdentity = HistoryIdentity {identity :: HistoryAction, contentId :: Int} @-}
data HistoryIdentity = HistoryIdentity {identity :: HistoryAction, contentId :: Int}
  deriving (Eq, Show)

{-@ data SdfCanonicalWitness = SdfCanonicalWitness {wBytes :: String, wContentId :: Int, wCanonicalized :: Bool} @-}
data SdfCanonicalWitness = SdfCanonicalWitness {wBytes :: String, wContentId :: Int, wCanonicalized :: Bool}
  deriving (Eq, Show)

{-@ data SdfCanonicalMorphism = SdfCanonicalMorphism
      { morphismFrom :: HistoryIdentity, toContentId :: Int, morphismWitness :: SdfCanonicalWitness
      , excitementSelected :: Bool } @-}
data SdfCanonicalMorphism = SdfCanonicalMorphism
  { morphismFrom :: HistoryIdentity
  , toContentId :: Int
  , morphismWitness :: SdfCanonicalWitness
  , excitementSelected :: Bool
  }
  deriving (Eq, Show)

data BehaviorEquivVerdict = Equivalent | Distinct
  deriving (Eq, Show)

data SdfCanonicalRefusal
  = CanonicalSdfMismatch Int Int
  | AliasWithoutCanonicalization Int
  | InventedEquivWithoutCanonical Int
  | SecondArgmin
  | GateRejected Int
  deriving (Eq, Show)

data SdfCanonicalVerdict = Admitted | AliasRefused | InventedEquivRefused | Inadmissible
  deriving (Eq, Show)

{-@ reflect canonicalSdf @-}
canonicalSdf :: HistoryAction -> String
canonicalSdf a = bytes a

{-@ reflect historyContentId @-}
historyContentId :: HistoryAction -> Int
historyContentId a = actionContentId a

{-@ reflect canonicalSdfBeq @-}
canonicalSdfBeq :: HistoryAction -> HistoryAction -> Bool
canonicalSdfBeq l r = bytes l == bytes r

{-@ reflect behaviorEquiv @-}
behaviorEquiv :: HistoryAction -> HistoryAction -> Bool
behaviorEquiv a b = canonicalSdf a == canonicalSdf b

-- | Lean's SDFCanonical: equal canonical SDFs are behaviour-equivalent (the proof is the hypothesis itself).
{-@ reflect sdfCanonical @-}
{-@ sdfCanonical
      :: a:HistoryAction -> b:HistoryAction -> {_:() | canonicalSdf a == canonicalSdf b} -> {v:() | behaviorEquiv a b} @-}
sdfCanonical :: HistoryAction -> HistoryAction -> () -> ()
sdfCanonical _ _ h = h

{-@ data SdfCanonicalAdmissibilityConjunct = SdfCanonicalAdmissibilityConjunct
      {gateOk :: Bool, conjunctCanonicalized :: Bool, excitementPreserves :: Bool} @-}
data SdfCanonicalAdmissibilityConjunct = SdfCanonicalAdmissibilityConjunct
  {gateOk :: Bool, conjunctCanonicalized :: Bool, excitementPreserves :: Bool}
  deriving (Eq, Show)

{-@ reflect sdfCanonicalConjunctAdmits @-}
sdfCanonicalConjunctAdmits :: SdfCanonicalAdmissibilityConjunct -> Bool
sdfCanonicalConjunctAdmits c = gateOk c && conjunctCanonicalized c && excitementPreserves c

{-@ reflect evaluateAliasWithoutCanonicalization @-}
evaluateAliasWithoutCanonicalization :: Bool -> SdfCanonicalVerdict
evaluateAliasWithoutCanonicalization aliasOnly = if aliasOnly then AliasRefused else Admitted

{-@ reflect evaluateInventedEquivWithoutCanonical @-}
evaluateInventedEquivWithoutCanonical :: Bool -> SdfCanonicalVerdict
evaluateInventedEquivWithoutCanonical invented = if invented then InventedEquivRefused else Admitted

{-@ reflect witnessFromHistoryIdentity @-}
witnessFromHistoryIdentity :: HistoryIdentity -> SdfCanonicalWitness
witnessFromHistoryIdentity h = SdfCanonicalWitness (canonicalSdf (identity h)) (contentId h) (canonicalized (identity h))

{-@ reflect sdfCanonicalTheorem @-}
sdfCanonicalTheorem :: HistoryAction -> HistoryAction -> Either BehaviorEquivVerdict SdfCanonicalRefusal
sdfCanonicalTheorem l r =
  if not (canonicalized l)
    then Right (AliasWithoutCanonicalization 0)
    else
      if not (canonicalized r)
        then Right (AliasWithoutCanonicalization 0)
        else
          if canonicalSdfBeq l r
            then Left Equivalent
            else Right (CanonicalSdfMismatch (historyContentId l) (historyContentId r))

{-@ reflect admitHistoryIdentityStep @-}
admitHistoryIdentityStep
  :: HistoryIdentity -> HistoryIdentity -> Either BehaviorEquivVerdict SdfCanonicalRefusal
  -> Either SdfCanonicalVerdict SdfCanonicalRefusal
admitHistoryIdentityStep _ _ (Right x) = Right x
admitHistoryIdentityStep l r (Left Distinct) =
  Right (CanonicalSdfMismatch (historyContentId (identity l)) (historyContentId (identity r)))
admitHistoryIdentityStep l r (Left Equivalent) =
  if contentId l /= historyContentId (identity l)
    then Right (InventedEquivWithoutCanonical (contentId l))
    else
      if contentId r /= historyContentId (identity r)
        then Right (InventedEquivWithoutCanonical (contentId r))
        else
          if contentId l /= contentId r
            then Right (CanonicalSdfMismatch (contentId l) (contentId r))
            else Left Admitted

{-@ reflect admitHistoryIdentity @-}
admitHistoryIdentity
  :: HistoryIdentity -> HistoryIdentity -> SdfCanonicalAdmissibilityConjunct -> Either SdfCanonicalVerdict SdfCanonicalRefusal
admitHistoryIdentity l r c =
  if not (sdfCanonicalConjunctAdmits c)
    then Right (GateRejected 0)
    else admitHistoryIdentityStep l r (sdfCanonicalTheorem (identity l) (identity r))

{-@ reflect applySdfCanonicalMorphism @-}
applySdfCanonicalMorphism
  :: HistoryIdentity -> Int -> SdfCanonicalAdmissibilityConjunct -> Bool -> Either SdfCanonicalMorphism SdfCanonicalRefusal
applySdfCanonicalMorphism i to c selected =
  if not (sdfCanonicalConjunctAdmits c)
    then Right (GateRejected (contentId i))
    else
      if not (canonicalized (identity i))
        then Right (AliasWithoutCanonicalization (contentId i))
        else
          if not selected
            then Right (CanonicalSdfMismatch (contentId i) to)
            else Left (SdfCanonicalMorphism i to (witnessFromHistoryIdentity i) selected)

{-@ reflect sdfCanonicalFixtureBytes @-}
sdfCanonicalFixtureBytes :: String
sdfCanonicalFixtureBytes = "sdf:v1:chair"

{-@ reflect sdfCanonicalFixtureContentId @-}
sdfCanonicalFixtureContentId :: Int
sdfCanonicalFixtureContentId = 12007

{-@ reflect sdfCanonicalFixtureAction @-}
sdfCanonicalFixtureAction :: HistoryAction
sdfCanonicalFixtureAction = HistoryAction sdfCanonicalFixtureBytes True sdfCanonicalFixtureContentId

{-@ reflect sdfCanonicalFixtureIdentity @-}
sdfCanonicalFixtureIdentity :: HistoryIdentity
sdfCanonicalFixtureIdentity = HistoryIdentity sdfCanonicalFixtureAction sdfCanonicalFixtureContentId

{-@ reflect sdfCanonicalFixtureIdentitySame @-}
sdfCanonicalFixtureIdentitySame :: HistoryIdentity
sdfCanonicalFixtureIdentitySame = HistoryIdentity sdfCanonicalFixtureAction sdfCanonicalFixtureContentId

{-@ reflect sdfCanonicalFixtureConjunct @-}
sdfCanonicalFixtureConjunct :: SdfCanonicalAdmissibilityConjunct
sdfCanonicalFixtureConjunct = SdfCanonicalAdmissibilityConjunct True True True

{-@ sdfCanonicalAliasRefused :: { evaluateAliasWithoutCanonicalization True == AliasRefused } @-}
sdfCanonicalAliasRefused :: ()
sdfCanonicalAliasRefused = ()

{-@ sdfCanonicalAdmittedWhenNotAlias :: { evaluateAliasWithoutCanonicalization False == Admitted } @-}
sdfCanonicalAdmittedWhenNotAlias :: ()
sdfCanonicalAdmittedWhenNotAlias = ()

{-@ sdfCanonicalInventedEquivRefused :: { evaluateInventedEquivWithoutCanonical True == InventedEquivRefused } @-}
sdfCanonicalInventedEquivRefused :: ()
sdfCanonicalInventedEquivRefused = ()

{-@ sdfCanonicalFixtureCanonicalSdfId :: { canonicalSdf sdfCanonicalFixtureAction == sdfCanonicalFixtureBytes } @-}
sdfCanonicalFixtureCanonicalSdfId :: ()
sdfCanonicalFixtureCanonicalSdfId = ()

{-@ sdfCanonicalFixtureByteEqualAdmitted
      :: { admitHistoryIdentity sdfCanonicalFixtureIdentity sdfCanonicalFixtureIdentitySame sdfCanonicalFixtureConjunct
             == Left Admitted } @-}
sdfCanonicalFixtureByteEqualAdmitted :: ()
sdfCanonicalFixtureByteEqualAdmitted = ()

{-@ sdfCanonicalFixtureApplyMorphismOk
      :: { applySdfCanonicalMorphism sdfCanonicalFixtureIdentity sdfCanonicalFixtureContentId sdfCanonicalFixtureConjunct True
             == Left (SdfCanonicalMorphism sdfCanonicalFixtureIdentity sdfCanonicalFixtureContentId
                        (witnessFromHistoryIdentity sdfCanonicalFixtureIdentity) True) } @-}
sdfCanonicalFixtureApplyMorphismOk :: ()
sdfCanonicalFixtureApplyMorphismOk = ()

{-@ sdfCanonicalFixtureWitnessPreservesBytes
      :: { wBytes (witnessFromHistoryIdentity sdfCanonicalFixtureIdentity) == sdfCanonicalFixtureBytes } @-}
sdfCanonicalFixtureWitnessPreservesBytes :: ()
sdfCanonicalFixtureWitnessPreservesBytes = ()

{-@ sdfCanonicalTheoremTautology
      :: a:HistoryAction -> {_:() | canonicalized a} -> { sdfCanonicalTheorem a a == Left Equivalent } @-}
sdfCanonicalTheoremTautology :: HistoryAction -> () -> ()
sdfCanonicalTheoremTautology _ _ = ()

-- | Lean equates the proof SDFCanonical a a rfl with rfl (proofs of one proposition are equal); a Haskell proof is
-- the unit value, so the twin is the named theorem applied at the fixture, which proves its behaviour equivalence.
{-@ sdfCanonicalNamedIdentityTautology :: { behaviorEquiv sdfCanonicalFixtureAction sdfCanonicalFixtureAction } @-}
sdfCanonicalNamedIdentityTautology :: ()
sdfCanonicalNamedIdentityTautology = sdfCanonical sdfCanonicalFixtureAction sdfCanonicalFixtureAction ()

{-@ sdfCanonicalAliasNotAdmitted :: { evaluateAliasWithoutCanonicalization True /= Admitted } @-}
sdfCanonicalAliasNotAdmitted :: ()
sdfCanonicalAliasNotAdmitted = ()

{-@ sdfCanonicalPositiveRefuseNotSilent :: { evaluateInventedEquivWithoutCanonical True /= Admitted } @-}
sdfCanonicalPositiveRefuseNotSilent :: ()
sdfCanonicalPositiveRefuseNotSilent = ()

{-@ sdfCanonical_namedOnHistoryIdentity :: { contentId sdfCanonicalFixtureIdentity == sdfCanonicalFixtureContentId } @-}
sdfCanonical_namedOnHistoryIdentity :: ()
sdfCanonical_namedOnHistoryIdentity = ()
