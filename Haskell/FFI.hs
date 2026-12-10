-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: MIT
{-# LANGUAGE ForeignFunctionInterface #-}
{-# LANGUAGE CApiFFI #-}

-- |
-- Module      : FFI
-- Description : Foreign-function interface bridging Haskell to the Rust UMST kernel
-- License     : MIT
--
-- = Architecture
--
-- The Rust kernel (@umst-core@) is compiled to a C-ABI dynamic library
-- (@libumst_ffi.dylib@ / @libumst_ffi.so@) via the @ffi-bridge/@ crate.
-- This module imports those C symbols and wraps them in safe Haskell
-- functions with proper resource management (bracket patterns) and
-- type marshalling.
--
-- The bridge exists for two reasons:
--
--   1. __Performance__: the Rust kernel is the production path; Haskell
--      calls into it for real gate evaluations.
--
--   2. __Correspondence validation__: the pure Haskell gate in "UMST"
--      and the Rust gate must agree on every input.  The property test
--      'prop_gateCorrespondence' generates random states and asserts
--      that @gateCheck old new dt == rustGateCheck old new dt@ for all
--      inputs.  Any divergence means either the Haskell model or the
--      Rust implementation has a bug — the formal layer (Agda/Coq)
--      arbitrates.
--
-- = FFI Safety
--
-- All foreign imports are declared @safe@, meaning GHC will release
-- the capability (allow other Haskell threads to run) while the
-- foreign call executes.  This is appropriate because:
--
--   * The Rust functions are pure computations (no callbacks into
--     Haskell, no GC interaction).
--   * They are fast (microseconds), so the overhead of a safe call
--     is negligible.
--   * We want the RTS to remain responsive during gate evaluation.
--
-- = Marshalling Strategy
--
-- * Primitive numerics (@Double@, @Float@, @Int32@) marshal directly.
-- * The opaque @UmstFilter@ handle is @Ptr ()@ on the Haskell side.
-- * @CThermodynamicState@ (a C struct returned by value) is handled
--   via a 'Foreign.Storable.Storable' instance and @alloca@/@peek@.
--   GHC's FFI does not support struct-by-value returns portably, so
--   we import a pointer-based shim (@umst_thermo_state_from_mix_ptr@)
--   that writes the result into caller-allocated memory.

module FFI
  ( -- * High-level wrappers
    rustGateCheck
  , rustDissipation
    -- * ABI gate (call before any other FFI from this process)
  , assertAbiCompatible
  , getAbiVersionPair
    -- * Property tests
  , prop_gateCorrespondence
  , runCorrespondenceTests
    -- * The PQ slot of the Rust-against-Haskell differential
  , PqEntry (..)
  , pqTable
  , pqPresentNames
  , runPqCorrespondence
  , runDignityCorrespondence
  , runEtaCogCorrespondence
  , runMedianConvergenceCorrespondence
  , runOrderStatisticsCorrespondence
  , runRhoMiCorrespondence
  ) where

import Control.Monad (when)
import Foreign
import Foreign.C.Types
import Foreign.C.String (CString, peekCString)
import Data.List (sort)
import System.IO         (hPutStrLn, stderr)

import UMST

------------------------------------------------------------------------
-- Raw C Imports
------------------------------------------------------------------------

-- | Stateless gate check (ABI 9).  Returns 1 if admissible, 0 if rejected.
-- Parameter order matches @umst_ffi.h@ exactly (no filter handle).
foreign import ccall safe "umst_gate_check"
  c_gate_check
    :: CDouble    -- old density
    -> CDouble    -- old free energy
    -> CDouble    -- old hydration
    -> CDouble    -- old strength
    -> CDouble    -- new density
    -> CDouble    -- new free energy
    -> CDouble    -- new hydration
    -> CDouble    -- new strength
    -> CDouble    -- new max strength
    -> CDouble    -- dt
    -> IO CInt

-- | Compute the internal dissipation rate \(D_{int} = -\rho\,\dot\psi\).
foreign import ccall safe "umst_dissipation"
  c_dissipation
    :: CDouble    -- old density
    -> CDouble    -- new density
    -> CDouble    -- old free energy
    -> CDouble    -- new free energy
    -> CDouble    -- dt
    -> IO CDouble

-- | Rust C-ABI aggregate for Phase M4 (`umst_credit_greedy_sum`).
foreign import ccall unsafe "umst_credit_greedy_sum"
  c_credit_greedy_sum
    :: CSize
    -> Ptr CDouble
    -> Ptr CUChar
    -> IO CDouble

-- | Rust C-ABI dignity step (Phase N3-FPD-a, `umst_dignity_step`).
foreign import ccall unsafe "umst_dignity_step"
  c_dignity_step
    :: CDouble -> CDouble -> CDouble -> CDouble -> IO CDouble

-- | Rust C-ABI η_cog (Phase N3-FPD-b, `umst_eta_cog`).
foreign import ccall unsafe "umst_eta_cog"
  c_eta_cog
    :: CDouble -> CDouble -> CDouble -> CDouble -> IO CDouble

-- | Rust C-ABI ρ-MI bits (`umst_rho_mi_bits`, Phase FPD-RhoEstimator).
foreign import ccall unsafe "umst_rho_mi_bits"
  c_rho_mi_bits :: CDouble -> IO CDouble

-- | Theorem-derived median warmup count (`uint64_t` / `Word64`).
foreign import ccall unsafe "umst_n_warmup"
  c_n_warmup :: CDouble -> CDouble -> CDouble -> IO Word64

-- | Theorem-derived order-statistics quantile budget (`uint64_t` / `Word64`).
foreign import ccall unsafe "umst_n_quantile"
  c_n_quantile :: CDouble -> CDouble -> CDouble -> CDouble -> IO Word64

-- | Current ABI tag from the loaded @libumst_ffi@ (must be @>=@ `umst_ffi_abi_version_expected()`).
foreign import ccall unsafe "umst_ffi_abi_version"
  c_umst_ffi_abi_version :: IO CUInt

-- | Minimum ABI level this @libumst_ffi@ build supports (see @UMST_FFI_ABI_VERSION_MIN_COMPATIBLE@ in @umst_ffi.h@).
foreign import ccall unsafe "umst_ffi_abi_version_expected"
  c_umst_ffi_abi_version_expected :: IO CUInt

-- | Read @(actual, min_compatible)@ from the loaded shared library (for diagnostics / smoke tests).
getAbiVersionPair :: IO (Word32, Word32)
getAbiVersionPair = do
  a <- c_umst_ffi_abi_version
  e <- c_umst_ffi_abi_version_expected
  pure (fromIntegral a, fromIntegral e)

-- | Fail fast if @libumst_ffi@ is too old (stale @LD_LIBRARY_PATH@ / forgotten rebuild).
--
-- External callers must run this before any other FFI entry point. Semantics: require
-- @umst_ffi_abi_version() >= umst_ffi_abi_version_expected()@ from the same @.so@.
assertAbiCompatible :: IO ()
assertAbiCompatible = do
  actualW <- c_umst_ffi_abi_version
  expectedW <- c_umst_ffi_abi_version_expected
  let actual = fromIntegral actualW :: Word32
      expected = fromIntegral expectedW :: Word32
  when (actual < expected) $
    ioError $
      userError $
        "UMST FFI ABI mismatch: loaded .so reports version "
          ++ show actual
          ++ ", Haskell bindings require version >= "
          ++ show expected
          ++ ". Rebuild libumst_ffi.so with `cargo build --release -p umst-ffi --features lean-ffi` and ensure LD_LIBRARY_PATH points to the current build."

------------------------------------------------------------------------
-- Safe Wrappers
------------------------------------------------------------------------

-- | High-level gate check via the Rust FFI (stateless ABI 9).
rustGateCheck :: ThermodynamicState -> ThermodynamicState -> Double -> IO Bool
rustGateCheck old proposed dt = do
  result <- c_gate_check
    (realToFrac $ density old)
    (realToFrac $ freeEnergy old)
    (realToFrac $ hydration old)
    (realToFrac $ strength old)
    (realToFrac $ density proposed)
    (realToFrac $ freeEnergy proposed)
    (realToFrac $ hydration proposed)
    (realToFrac $ strength proposed)
    (realToFrac $ maxStrength proposed)
    (realToFrac dt)
  pure (result == 1)

-- | Compute dissipation via the Rust kernel.
--
-- \(D_{int} = -\rho_{avg} \cdot \dot\psi\)
--
-- Returns the dissipation rate in J/(kg·s).
rustDissipation
  :: Double  -- ^ Old density
  -> Double  -- ^ New density
  -> Double  -- ^ Old free energy
  -> Double  -- ^ New free energy
  -> Double  -- ^ Δt
  -> IO Double
rustDissipation oldRho newRho oldPsi newPsi dt = do
  result <- c_dissipation
    (realToFrac oldRho)
    (realToFrac newRho)
    (realToFrac oldPsi)
    (realToFrac newPsi)
    (realToFrac dt)
  pure (realToFrac result)

------------------------------------------------------------------------
-- Property Tests
------------------------------------------------------------------------

-- | Property test: the pure Haskell gate and the Rust FFI gate must
-- agree on every input.
--
-- This function generates a single random-ish test case from the
-- given seed parameters and checks correspondence.  In production,
-- wrap this with QuickCheck's @forAll@ and an @Arbitrary@ instance
-- for 'ThermodynamicState' to get exhaustive coverage:
--
-- @
--   import Test.QuickCheck
--
--   instance Arbitrary ThermodynamicState where
--     arbitrary = ThermodynamicState
--       \<$\> choose (1800, 2600)   -- density
--       \<*\> choose (-450, 0)      -- free energy
--       \<*\> choose (0, 1)         -- hydration
--       \<*\> choose (0, 80)        -- strength
--       \<*\> choose (20, 100)      -- max strength
--
--   prop_gate :: ThermodynamicState -> ThermodynamicState -> Positive Double -> Property
--   prop_gate old new (Positive dt) = ioProperty $ prop_gateCorrespondence old new dt
-- @
--
-- The test is the keystone of the verification stack: Agda proves the
-- gate /correct/, this test proves the Rust implementation /faithful/
-- to the Haskell reference, and the Haskell reference mirrors the Agda
-- specification.  Any break in this chain is a bug.
prop_gateCorrespondence
  :: ThermodynamicState  -- ^ Old state
  -> ThermodynamicState  -- ^ Proposed state
  -> Double              -- ^ Δt (must be > 0)
  -> IO Bool
prop_gateCorrespondence old proposed dt = do
  let haskellResult = accepted (gateCheck old proposed dt)
  rustResult <- rustGateCheck old proposed dt
  let ok = haskellResult == rustResult
  if ok
    then pure True
    else do
      hPutStrLn stderr $ unlines
        [ "CORRESPONDENCE FAILURE"
        , "  old:      " ++ show old
        , "  proposed: " ++ show proposed
        , "  dt:       " ++ show dt
        , "  haskell:  " ++ show haskellResult
        , "  rust:     " ++ show rustResult
        ]
      pure False

-- | Run a batch of correspondence tests with representative states.
--
-- Covers the critical corners of the state space:
--   * Identity transition (old == new) — must always pass
--   * Forward hydration — must always pass (Theorem 1)
--   * Reverse hydration — must always fail
--   * Mass violation — must always fail
--   * Energy violation (spontaneous free-energy increase) — must always fail
runCorrespondenceTests :: IO Bool
runCorrespondenceTests = do
  let base  = fromMix 0.45 0.5 20.0
      advanced = fromMix 0.45 0.7 20.0
      badMass  = base { density = density base + 200.0 }
      badHyd   = base { hydration = hydration base - 0.1 }
      badPsi   = base { freeEnergy = freeEnergy base + 100.0 }
      dt       = 3600.0

  results <- sequence
    [ prop_gateCorrespondence base base dt
    , prop_gateCorrespondence base advanced dt
    , prop_gateCorrespondence base badMass dt
    , prop_gateCorrespondence base badHyd dt
    , prop_gateCorrespondence base badPsi dt
    ]

  creditOk <- runCreditGreedyCorrespondence
  dignityOk <- runDignityCorrespondence
  etaOk <- runEtaCogCorrespondence
  rhoOk <- runRhoMiCorrespondence
  medianOk <- runMedianConvergenceCorrespondence
  orderStatsOk <- runOrderStatisticsCorrespondence

  let gateOk = and results
      allPassed =
        gateOk
          && creditOk
          && dignityOk
          && etaOk
          && rhoOk
          && medianOk
          && orderStatsOk
  if allPassed
    then putStrLn "All correspondence tests passed."
    else
      putStrLn $
        "FAILED: "
          ++ show (length (filter not results))
          ++ " gate divergence(s); credit greedy "
          ++ if creditOk then "ok; " else "FAILED; "
          ++ "dignity step "
          ++ if dignityOk then "ok; " else "FAILED; "
          ++ "eta_cog "
          ++ if etaOk then "ok; " else "FAILED; "
          ++ "rho_mi_bits "
          ++ if rhoOk then "ok; " else "FAILED; "
          ++ "n_warmup "
          ++ if medianOk then "ok; " else "FAILED; "
          ++ "n_quantile "
          ++ if orderStatsOk then "ok." else "FAILED."
  pure allPassed

-- | Deterministic 100 seeds: Haskell filter-sum vs `umst_credit_greedy_sum`.
runCreditGreedyCorrespondence :: IO Bool
runCreditGreedyCorrespondence = go 0
 where
  go :: Int -> IO Bool
  go seed
    | seed >= 100 = pure True
    | otherwise = do
        let n = (seed * 17) `mod` 24
            idxs = [0 .. n - 1]
            ws =
              [ fromIntegral ((seed * 1103515245 + i * 12345) `mod` 100000) / 1317.0
              | i <- idxs
              ]
            bs = [ (seed + i) `mod` 3 /= 0 | i <- idxs ]
            hs = sum [ w | (w, b) <- zip ws bs, b ]
        ok <- rustCreditSum ws bs
        if abs (ok - hs) <= 1e-9 then go (seed + 1) else report seed hs ok >> pure False

  report :: Int -> Double -> Double -> IO ()
  report seed hs rv =
    hPutStrLn stderr $
      unlines
        [ "CREDIT_GREEDY_CORRESPONDENCE_FAILURE"
        , "  seed:    " ++ show seed
        , "  haskell: " ++ show hs
        , "  rust:    " ++ show rv
        ]

rustCreditSum :: [Double] -> [Bool] -> IO Double
rustCreditSum ws bs
  | length ws /= length bs =
      hPutStrLn stderr "rustCreditSum: length mismatch" >> pure (0 / 0)
  | null ws =
      pure 0.0
  | otherwise =
      let n = length ws
          flags = map (\b -> if b then 1 else 0 :: CUChar) bs
       in withArray (map realToFrac ws :: [CDouble]) $ \pw ->
            withArray flags $ \pf -> do
              r <- c_credit_greedy_sum (fromIntegral n) pw pf
              pure (realToFrac r)

-- | Pure Haskell reference for `umst_dignity_step` (must match `test/Dignity.hs`).
haskellDignityStep :: Double -> Double -> Double -> Double -> Double
haskellDignityStep tK cur mi e =
  let kb = 1.380649e-23
      lb = kb * max tK 0 * log 2
      honest = lb * mi <= e
   in if honest then min 10 (cur + mi) else cur

rustDignityStep :: Double -> Double -> Double -> Double -> IO Double
rustDignityStep tK cur mi e = do
  r <-
    c_dignity_step
      (realToFrac tK)
      (realToFrac cur)
      (realToFrac mi)
      (realToFrac e)
  pure (realToFrac r)

-- | Deterministic 120 seeds: Haskell dignity step vs `umst_dignity_step`.
runDignityCorrespondence :: IO Bool
runDignityCorrespondence = go 0
 where
  go :: Int -> IO Bool
  go seed
    | seed >= 120 = pure True
    | otherwise = do
        let tK = 200 + fromIntegral (seed `mod` 400)
            cur = fromIntegral (seed `mod` 1000) / 137.0
            mi = fromIntegral ((seed * 7) `mod` 50) / 10.0
            e = fromIntegral ((seed * 11) `mod` 8000) / 3.0
            hs = haskellDignityStep tK cur mi e
        rv <- rustDignityStep tK cur mi e
        if abs (rv - hs) <= 1e-9
          then go (seed + 1)
          else
            hPutStrLn stderr (unlines ["DIGNITY_CORRESPONDENCE_FAILURE", "  seed: " ++ show seed, "  hs: " ++ show hs, "  rust: " ++ show rv])
              >> pure False

-- | Pure Haskell reference for `umst_eta_cog` (must match `test/EtaCog.hs` `etaCog`).
haskellEtaCog :: Double -> Double -> Double -> Double -> Double
haskellEtaCog tK d mi e =
  let kb = 1.380649e-23
      lb = kb * max tK 0 * log 2
      denom = e + lb
   in if tK > 0 && d >= 0 && mi >= 0 && e >= 0 && denom > 0 then d * mi / denom else 0

rustEtaCog :: Double -> Double -> Double -> Double -> IO Double
rustEtaCog tK d mi e = do
  r <-
    c_eta_cog
      (realToFrac tK)
      (realToFrac d)
      (realToFrac mi)
      (realToFrac e)
  pure (realToFrac r)

-- | Deterministic 120 seeds: Haskell η_cog vs `umst_eta_cog`.
runEtaCogCorrespondence :: IO Bool
runEtaCogCorrespondence = go 0
 where
  go :: Int -> IO Bool
  go seed
    | seed >= 120 = pure True
    | otherwise = do
        let tK = 210 + fromIntegral (seed `mod` 390)
            d = fromIntegral (seed `mod` 900) / 120.0
            mi = fromIntegral ((seed * 5) `mod` 40) / 11.0
            e = fromIntegral ((seed * 13) `mod` 7000) / 4.0
            hs = haskellEtaCog tK d mi e
        rv <- rustEtaCog tK d mi e
        if abs (rv - hs) <= 1e-9
          then go (seed + 1)
          else
            hPutStrLn stderr (unlines ["ETA_COG_CORRESPONDENCE_FAILURE", "  seed: " ++ show seed, "  hs: " ++ show hs, "  rust: " ++ show rv])
              >> pure False

-- | Pure Haskell reference for `umst_rho_mi_bits` (must match `test/RhoEstimator.hs` `rhoMiBits`).
haskellRhoMiBits :: Double -> Double
haskellRhoMiBits rho =
  let r = max (-0.9999) (min 0.9999 rho)
      z = 1 - r * r
   in if z <= 0 then 0 else -0.5 * log z / log 2

rustRhoMiBits :: Double -> IO Double
rustRhoMiBits rho = do
  r <- c_rho_mi_bits (realToFrac rho)
  pure (realToFrac r)

-- | Deterministic 120 seeds: Haskell ρ-MI vs `umst_rho_mi_bits` (ρ ∈ [0, 0.99]).
runRhoMiCorrespondence :: IO Bool
runRhoMiCorrespondence = go 0
 where
  go :: Int -> IO Bool
  go seed
    | seed >= 120 = pure True
    | otherwise = do
        let rho =
              fromIntegral ((seed * 7919) `mod` 1000) / 1000 * 0.99
            hs = haskellRhoMiBits rho
        rv <- rustRhoMiBits rho
        if abs (rv - hs) <= 1e-9
          then go (seed + 1)
          else
            hPutStrLn stderr (unlines ["RHO_MI_CORRESPONDENCE_FAILURE", "  seed: " ++ show seed, "  rho: " ++ show rho, "  hs: " ++ show hs, "  rust: " ++ show rv])
              >> pure False

-- | Pure Haskell reference for `umst_n_warmup` (must match `test/MedianConvergence.hs`).
haskellNWarmup :: Double -> Double -> Double -> Word64
haskellNWarmup eps del rhoMn
  | eps > 0 && del > 0 && del < 1 && rhoMn > 0 =
      let b = (2 / (eps * eps * rhoMn * rhoMn)) * log (2 / del)
          n = ceiling b :: Integer
          n' = max 1 n
       in fromIntegral n'
  | otherwise = error "haskellNWarmup: invalid arguments"

rustNWarmup :: Double -> Double -> Double -> IO Word64
rustNWarmup eps del rho = do
  r <-
    c_n_warmup
      (realToFrac eps)
      (realToFrac del)
      (realToFrac rho)
  pure r

-- | Deterministic 120 seeds: Haskell `n_warmup` vs `umst_n_warmup` (exact `Word64` equality).
runMedianConvergenceCorrespondence :: IO Bool
runMedianConvergenceCorrespondence = go 0
 where
  go :: Int -> IO Bool
  go seed
    | seed >= 120 = pure True
    | otherwise = do
        let eps = 0.05 + fromIntegral (seed `mod` 50) / 100.0
            del = 0.02 + fromIntegral ((seed * 7) `mod` 70) / 100.0
            rho = 0.08 + fromIntegral ((seed * 13) `mod` 90) / 100.0
            hs = haskellNWarmup eps del rho
        rv <- rustNWarmup eps del rho
        if hs == rv
          then go (seed + 1)
          else
            hPutStrLn stderr (unlines ["N_WARMUP_CORRESPONDENCE_FAILURE", "  seed: " ++ show seed, "  eps: " ++ show eps, "  del: " ++ show del, "  rho: " ++ show rho, "  hs: " ++ show hs, "  rust: " ++ show rv])
              >> pure False

-- | Pure Haskell reference for `umst_n_quantile` (must match `test/MedianConvergence.hs` `nWarmup` when inputs are valid).
haskellNQuantile :: Double -> Double -> Double -> Double -> Word64
haskellNQuantile eps del rhoMn q
  | eps > 0 && del > 0 && del < 1 && rhoMn > 0 && q > 0 && q < 1 =
      haskellNWarmup eps del rhoMn
  | otherwise = error "haskellNQuantile: invalid arguments"

rustNQuantile :: Double -> Double -> Double -> Double -> IO Word64
rustNQuantile eps del rho q = do
  r <-
    c_n_quantile
      (realToFrac eps)
      (realToFrac del)
      (realToFrac rho)
      (realToFrac q)
  pure r

-- | Deterministic 120 seeds: Haskell `nQuantile` vs `umst_n_quantile` (exact `Word64` equality).
runOrderStatisticsCorrespondence :: IO Bool
runOrderStatisticsCorrespondence = go 0
 where
  go :: Int -> IO Bool
  go seed
    | seed >= 120 = pure True
    | otherwise = do
        let eps = 0.05 + fromIntegral (seed `mod` 50) / 100.0
            del = 0.02 + fromIntegral ((seed * 7) `mod` 70) / 100.0
            rho = 0.08 + fromIntegral ((seed * 13) `mod` 90) / 100.0
            q = 0.05 + fromIntegral ((seed * 17) `mod` 90) / 100.0
            hs = haskellNQuantile eps del rho q
        rv <- rustNQuantile eps del rho q
        if hs == rv
          then go (seed + 1)
          else
            hPutStrLn stderr (unlines ["N_QUANTILE_CORRESPONDENCE_FAILURE", "  seed: " ++ show seed, "  eps: " ++ show eps, "  del: " ++ show del, "  rho: " ++ show rho, "  q: " ++ show q, "  hs: " ++ show hs, "  rust: " ++ show rv])
              >> pure False

------------------------------------------------------------------------
-- The PQ slot (FORMAL-FFI-DIFFERENTIAL-RUNS-IN-PREFLIGHT-AND-CI)
------------------------------------------------------------------------

-- | One PQ function of the differential: 'Present' with its exported symbol and the check that runs the Rust
-- function against the Haskell specification over the proved input range, or 'Absent' naming the cell that adds
-- it. FORMAL-PQ-MODULAR-REDUCTION-BOUNDS and FORMAL-PQ-NTT-IS-NEGACYCLIC-MULTIPLICATION turn their rows Present.
data PqEntry
  = Present String (IO Bool)
  | Absent String String

-- | Every PQ function of family 1, in one table that Rust's @umst_ffi_pq_table@ must agree with.
pqTable :: [PqEntry]
pqTable =
  [ Present "umst_pq_combiner_input" runCombinerInputCorrespondence
  , Absent "umst_pq_montgomery_mlkem" "FORMAL-PQ-MODULAR-REDUCTION-BOUNDS"
  , Absent "umst_pq_barrett_mlkem" "FORMAL-PQ-MODULAR-REDUCTION-BOUNDS"
  , Absent "umst_pq_montgomery_mldsa" "FORMAL-PQ-MODULAR-REDUCTION-BOUNDS"
  , Absent "umst_pq_reduce32_mldsa" "FORMAL-PQ-MODULAR-REDUCTION-BOUNDS"
  , Absent "umst_pq_caddq" "FORMAL-PQ-MODULAR-REDUCTION-BOUNDS"
  , Absent "umst_pq_mlkem_ntt" "FORMAL-PQ-NTT-IS-NEGACYCLIC-MULTIPLICATION"
  , Absent "umst_pq_mlkem_intt" "FORMAL-PQ-NTT-IS-NEGACYCLIC-MULTIPLICATION"
  , Absent "umst_pq_mlkem_basemul" "FORMAL-PQ-NTT-IS-NEGACYCLIC-MULTIPLICATION"
  , Absent "umst_pq_mldsa_ntt" "FORMAL-PQ-NTT-IS-NEGACYCLIC-MULTIPLICATION"
  , Absent "umst_pq_mldsa_intt" "FORMAL-PQ-NTT-IS-NEGACYCLIC-MULTIPLICATION"
  ]

------------------------------------------------------------------------
-- The hybrid combiner input (FORMAL-PQ-HYBRID-COMBINER-AND-DOWNGRADE-REFUSAL)
------------------------------------------------------------------------

-- | @umst_pq_combiner_input(profile, suite_tag, ptrs, lens, out, out_cap, out_len)@; @ptrs@ and @lens@ hold the six
-- components in the field order K1, K2, c1, c2, ek1, ek2 (umst_ffi.h).
foreign import ccall unsafe "umst_pq_combiner_input"
  c_umst_pq_combiner_input
    :: Word8 -> Word16 -> Ptr (Ptr Word8) -> Ptr CSize -> Ptr Word8 -> CSize -> Ptr CSize -> IO Int32

-- | The specification of the combiner input: K1 ++ K2 ++ c1 ++ c2 ++ ek1 ++ ek2 ++ dom, each field of the length its
-- suite fixes, with dom the label @"UMST hybrid KEM combiner"@ followed by the suite tag, big-endian. The field order
-- is the one the cell's filing states for NIST SP 800-227 section 4.6.3 (Cited-unopened until
-- PQ-STANDARDS-CITATIONS-OPENED-AT-SOURCE).
combinerInputSpec :: Word16 -> [[Word8]] -> [Word8]
combinerInputSpec tag fields =
  concat fields ++ map (fromIntegral . fromEnum) "UMST hybrid KEM combiner"
    ++ [fromIntegral (tag `shiftR` 8), fromIntegral (tag .&. 0xff)]

-- | The Rust combiner input of six components: the return code and, on success, the bytes it wrote.
rustCombinerInput :: Word8 -> Word16 -> [[Word8]] -> IO (Int32, [Word8])
rustCombinerInput profile tag comps =
  withPairs comps [] $ \pairs ->
    withArray (map fst pairs) $ \ptrs ->
      withArray (map (fromIntegral . snd) pairs) $ \lens -> do
        let cap = 4096
        allocaBytes cap $ \out -> alloca $ \outLen -> do
          poke outLen 0
          code <- c_umst_pq_combiner_input profile tag ptrs lens out (fromIntegral cap) outLen
          n <- peek outLen
          bytes <- if code == 0 then peekArray (fromIntegral n) out else pure []
          pure (code, bytes)
  where
    withPairs :: [[Word8]] -> [(Ptr Word8, Int)] -> ([(Ptr Word8, Int)] -> IO a) -> IO a
    withPairs [] acc k = k (reverse acc)
    withPairs (c : cs) acc k = withArrayLen c $ \n p -> withPairs cs ((p, n) : acc) k

-- | A deterministic stream of 64-bit values (a linear congruential generator), so the check is a function of its seed.
lcgStream :: Word64 -> [Word64]
lcgStream = map (`shiftR` 33) . drop 1 . iterate (\x -> x * 6364136223846793005 + 1442695040888963407)

-- | Six components of an X25519MLKEM768 offer: K1, K2, c2 and ek2 of 32 bytes, c1 of 1088 bytes and ek1 an ML-KEM-768
-- encapsulation key of 1184 bytes (FIPS 203 Table 3) whose 12-bit segments are below q = 3329, so it passes the
-- section 7.2 check: coefficient pairs packed in three bytes (ByteEncode12), then a 32-byte rho.
genCombinerOffer :: Word64 -> [[Word8]]
genCombinerOffer seed = [take 32 (field 1), take 32 (field 2), take 1088 (field 3), take 32 (field 4), ek, take 32 (field 6)]
  where
    field :: Word64 -> [Word8]
    field i = map fromIntegral (lcgStream (seed * 8 + i))
    coeffs = map (`mod` 3329) (lcgStream (seed * 8 + 7)) :: [Word64]
    pack (a : b : rest) =
      fromIntegral (a .&. 0xff) : fromIntegral ((a `shiftR` 8) .|. ((b .&. 0x0f) `shiftL` 4))
        : fromIntegral (b `shiftR` 4) : pack rest
    pack _ = []
    ek = take 1152 (pack coeffs) ++ take 32 (field 5)

-- | The Rust combiner input against 'combinerInputSpec' on 64 generated offers, then every refusal code on one offer:
-- a classical-only suite and a suite of another level are downgrades (3), a tag naming no suite and a non-hybrid
-- suite have no domain (4), a wrong-length component is unchecked (5), the CNSA 2.0 profile is unjudged (6), an ek1
-- with a coefficient equal to q is refused by the key check (7) and profile byte 0 names no profile (8).
runCombinerInputCorrespondence :: IO Bool
runCombinerInputCorrespondence = do
  agreed <- mapM agree [0 .. 63]
  refused <- mapM refuse cases
  pure (and agreed && and refused)
  where
    tag = 0x11EC
    agree seed = do
      let comps = genCombinerOffer seed
      (code, out) <- rustCombinerInput 1 tag comps
      let ok = code == 0 && out == combinerInputSpec tag comps
      when (not ok) $ hPutStrLn stderr ("COMBINER_INPUT_CORRESPONDENCE_FAILURE seed " ++ show seed ++ " code " ++ show code)
      pure ok
    base = genCombinerOffer 99
    setAt i x xs = take i xs ++ [x] ++ drop (i + 1) xs
    badEk = case base !! 4 of
      (_ : b1 : rest) -> 0x01 : ((b1 .&. 0xf0) .|. 0x0d) : rest
      short -> short
    cases =
      [ ("classical-only", 1, 0xF00A, base, 3)
      , ("level mismatch", 1, 0x11ED, base, 3)
      , ("unknown tag", 1, 0x0000, base, 4)
      , ("not hybrid", 1, 0xF001, base, 4)
      , ("k2 empty", 1, tag, setAt 1 [] base, 5)
      , ("c1 long", 1, tag, setAt 2 (replicate 1089 0) base, 5)
      , ("cnsa2", 2, tag, base, 6)
      , ("ek1 coefficient q", 1, tag, setAt 4 badEk base, 7)
      , ("profile 0", 0, tag, base, 8)
      ]
    refuse (what, profile, t, comps, want) = do
      (code, out) <- rustCombinerInput profile t comps
      let ok = code == want && null out
      when (not ok) $ hPutStrLn stderr ("COMBINER_INPUT_REFUSAL_FAILURE " ++ what ++ " code " ++ show code ++ " want " ++ show (want :: Int32))
      pure ok

-- | The Present names, sorted.
pqPresentNames :: [String]
pqPresentNames = sort [n | Present n _ <- pqTable]

foreign import ccall unsafe "umst_ffi_pq_table"
  c_umst_ffi_pq_table :: IO CString

-- | Prints both tables (@PQ-TABLE-HASKELL:@ and @PQ-TABLE-RUST:@, comma-separated Present names, read by
-- ffi-bridge/tests/pq_ffi_table.rs), each Absent row with its cell, and runs every Present check. False when the
-- two tables differ or a check fails; an Absent row is never counted as a pass.
runPqCorrespondence :: IO Bool
runPqCorrespondence = do
  rust <- sort . lines <$> (c_umst_ffi_pq_table >>= peekCString)
  putStrLn ("PQ-TABLE-HASKELL: " ++ commaJoin pqPresentNames)
  putStrLn ("PQ-TABLE-RUST: " ++ commaJoin rust)
  mapM_ (\(n, c) -> putStrLn ("PQ-ABSENT " ++ n ++ " " ++ c)) [(n, c) | Absent n c <- pqTable]
  let agree = rust == pqPresentNames
  when (not agree) $ hPutStrLn stderr "PQ table mismatch: Rust and Haskell name different Present functions"
  results <- mapM (\(n, check) -> do ok <- check; when (not ok) (hPutStrLn stderr ("PQ check failed: " ++ n)); pure ok)
                  [(n, check) | Present n check <- pqTable]
  pure (agree && and results)
  where
    commaJoin [] = ""
    commaJoin (x : xs) = x ++ concatMap (',' :) xs
