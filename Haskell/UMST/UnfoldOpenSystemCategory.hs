-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | UMST.UnfoldOpenSystemCategory (UNFOLD-OPEN-SYSTEM-CATEGORY):
-- LiquidHaskell refinement twin of Lean/UnfoldOpenSystemCategory.lean,
-- Coq/UnfoldOpenSystemCategory.v, and Agda/UnfoldOpenSystemCategory.agda.

module UMST.UnfoldOpenSystemCategory
  ( OpenStep (..)
  , stepAdmissible
  , idStep
  , seqComp
  , parComp
  , openIdAdmissible
  , openCompAdmissible
  , openParallelAdmissible
  , diracInterconnectionDescent
  , openSeqAssoc
  ) where

import UMST.CoreAdmissibleQ (QNum, ratQ, ratQ_zero)

{-@ data OpenStep = OpenStep { stepV0 :: QNum, stepV1 :: QNum, stepSupply :: QNum } @-}
data OpenStep = OpenStep { stepV0 :: QNum, stepV1 :: QNum, stepSupply :: QNum } deriving (Eq)

{-@ reflect stepAdmissible @-}
stepAdmissible :: OpenStep -> Bool
stepAdmissible st = stepV1 st - stepV0 st <= stepSupply st

{-@ reflect idStep @-}
idStep :: QNum -> OpenStep
idStep v = OpenStep v v (ratQ 0)

{-@ reflect seqComp @-}
seqComp :: OpenStep -> OpenStep -> OpenStep
seqComp st1 st2 = OpenStep (stepV0 st1) (stepV1 st2) (stepSupply st1 + stepSupply st2)

{-@ reflect parComp @-}
parComp :: OpenStep -> OpenStep -> OpenStep
parComp st1 st2 =
  OpenStep (stepV0 st1 + stepV0 st2) (stepV1 st1 + stepV1 st2) (stepSupply st1 + stepSupply st2)

{-@ openIdAdmissible :: v:QNum -> { v':() | stepAdmissible (idStep v) } @-}
openIdAdmissible :: QNum -> ()
openIdAdmissible _ = ratQ_zero

{-@ openCompAdmissible
      :: st1:{ OpenStep | stepAdmissible st1 }
      -> st2:{ OpenStep | stepAdmissible st2 && stepV1 st1 == stepV0 st2 }
      -> { v:() | stepAdmissible (seqComp st1 st2) } @-}
openCompAdmissible :: OpenStep -> OpenStep -> ()
openCompAdmissible _ _ = ()

{-@ openParallelAdmissible
      :: st1:{ OpenStep | stepAdmissible st1 }
      -> st2:{ OpenStep | stepAdmissible st2 }
      -> { v:() | stepAdmissible (parComp st1 st2) } @-}
openParallelAdmissible :: OpenStep -> OpenStep -> ()
openParallelAdmissible _ _ = ()

{-@ diracInterconnectionDescent
      :: st1:{ OpenStep | stepAdmissible st1 }
      -> st2:{ OpenStep | stepAdmissible st2 && stepSupply st1 + stepSupply st2 == 0 }
      -> { v:() | stepV1 (parComp st1 st2) <= stepV0 (parComp st1 st2) } @-}
diracInterconnectionDescent :: OpenStep -> OpenStep -> ()
diracInterconnectionDescent _ _ = ()

{-@ openSeqAssoc
      :: a:OpenStep -> b:OpenStep -> c:OpenStep
      -> { v:() | seqComp (seqComp a b) c == seqComp a (seqComp b c) } @-}
openSeqAssoc :: OpenStep -> OpenStep -> OpenStep -> ()
openSeqAssoc _ _ _ = ()
