-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | MaterialTerm (FORMAL-MATERIAL-TERM-ADMISSIBLE-BY-INDUCTION):
-- LiquidHaskell refinement twin of Lean/MaterialTerm.lean.
module MaterialTerm
  ( phaseAdmissible
  , mixAdmissible
  , processAdmissible
  , coupleAdmissible
  , openAdmissible
  , absentAdmissible
  ) where

import UMST.CoreAdmissibleQ (QNum, ratQ)

-- 1. material_term.phase_admissible
{-@ phaseAdmissible :: d:{ QNum | 0 <= d } -> { v:() | 0 <= d } @-}
phaseAdmissible :: QNum -> ()
phaseAdmissible _ = ()

-- 2. material_term.mix_admissible
{-@ mixAdmissible
      :: w1:{ QNum | 0 <= w1 } -> w2:{ QNum | 0 <= w2 }
      -> d1:{ QNum | 0 <= d1 } -> d2:{ QNum | 0 <= d2 }
      -> { v:() | 0 <= w1 * d1 + w2 * d2 } @-}
mixAdmissible :: QNum -> QNum -> QNum -> QNum -> ()
mixAdmissible w1 w2 d1 d2 =
  if w1 * d1 >= ratQ 0 && w2 * d2 >= ratQ 0 then () else ()

-- 3. material_term.process_admissible
{-@ processAdmissible
      :: workFloor:{ QNum | 0 <= workFloor } -> d:{ QNum | workFloor <= d }
      -> { v:() | 0 <= d } @-}
processAdmissible :: QNum -> QNum -> ()
processAdmissible _ _ = ()

-- 4. material_term.couple_admissible
{-@ coupleAdmissible
      :: d1:{ QNum | 0 <= d1 } -> d2:{ QNum | 0 <= d2 } -> seamD:{ QNum | 0 <= seamD }
      -> { v:() | 0 <= d1 + d2 + seamD } @-}
coupleAdmissible :: QNum -> QNum -> QNum -> ()
coupleAdmissible _ _ _ = ()

-- 5. material_term.open_admissible
{-@ openAdmissible
      :: dInt:{ QNum | 0 <= dInt } -> wIn:QNum -> massFlux:{ QNum | 0 <= wIn + massFlux }
      -> { v:() | 0 <= dInt + (wIn + massFlux) } @-}
openAdmissible :: QNum -> QNum -> QNum -> ()
openAdmissible _ _ _ = ()

-- 6. material_term.absent_admissible
{-@ absentAdmissible :: () -> { v:() | 0 <= 0 } @-}
absentAdmissible :: () -> ()
absentAdmissible () = ()
