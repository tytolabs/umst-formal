-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: MIT
-- | Runs 'FFI.runCorrespondenceTests' when the package is built with @-f with-ffi@.
-- That suite includes 'FFI.runEtaCogCorrespondence', 'FFI.runRhoMiCorrespondence' (≥120 seeds each, |diff| ≤ 1e-9),
-- and 'FFI.runMedianConvergenceCorrespondence' (120 seeds, exact Word64) alongside gate / credit / dignity.
-- 'FFI.runPqCorrespondence' prints the PQ tables of both sides and runs every Present PQ check.
-- The first Present PQ row is @umst_pq_combiner_input@ (FORMAL-PQ-HYBRID-COMBINER-AND-DOWNGRADE-REFUSAL): the Rust
-- combiner input against 'FFI.combinerInputSpec' on generated offers, and its refusal codes.
-- See Docs/PROOF-REPLAY.md.
module Main (main) where

import FFI (assertAbiCompatible, runCorrespondenceTests, runPqCorrespondence)
import System.Exit (exitFailure, exitSuccess)

main :: IO ()
main = do
  assertAbiCompatible
  ok <- runCorrespondenceTests
  pq <- runPqCorrespondence
  if ok && pq then exitSuccess else exitFailure
