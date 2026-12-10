// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! The lattice arithmetic of FIPS 203 (ML-KEM) and FIPS 204 (ML-DSA) over the integer rows of this crate
//! (W-PQ-FORMAL): the prime fields and their roots, the modular reductions over machine words, and the
//! number-theoretic transforms. No value here is typed in: each modulus, root, scale and reduction constant is a
//! generated `const` of [`crate::integers`], so a change in the proved table changes this code at compile time, and
//! the facts the proofs state are re-checked here at compile time at zero run-time cost.
//!
//! It lives in umst-constants because this crate is the greatest lower bound of its callers (umst-math's crypto
//! home and the ffi-bridge that runs the differential against the Haskell specification).
//!
//! Inputs with a stated range are typed: an input outside its range is a [`PqArithRefusal`] at the edge, never
//! wrapped, clamped or defaulted.

pub mod codec;
pub mod field;
pub mod ntt;
pub mod reduce;

/// Why a lattice input is refused.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PqArithRefusal {
    /// A reduction input outside the half-open range its correctness lemma is stated on.
    InputOutOfRange {
        input: i64,
        low: i64,
        high_exclusive: i64,
    },
    /// A polynomial coefficient that is not a canonical representative in `[0, q)`.
    CoefficientNotReduced {
        index: usize,
        value: u32,
        modulus: u32,
    },
}
