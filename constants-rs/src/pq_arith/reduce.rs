// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! Modular reduction over machine words (FORMAL-PQ-MODULAR-REDUCTION-BOUNDS, runtime side). Each function is the
//! Int model of its parity row, written on the words the row's word-size policy names; the input ranges are the
//! half-open ranges the theorems are stated on, and an input outside one is a typed refusal at the edge.
//!
//! | Row | Input | Output |
//! |---|---|---|
//! | pq.montgomery_mlkem | −2^15·q ≤ a < 2^15·q (i32) | r ≡ a·2^−16, −q < r < q (i16) |
//! | pq.barrett_mlkem | every i16 | r ≡ a, \|r\| ≤ (q − 1)/2 |
//! | pq.montgomery_mldsa | −2^31·q ≤ a < 2^31·q (i64) | r ≡ a·2^−32, −q < r < q (i32) |
//! | pq.mldsa_reduce32 | a ≤ 2^31 − 2^22 − 1 (i32) | r ≡ a, −6283009 ≤ r ≤ 6283008 |
//! | pq.caddq (generic in q; at 3329 on i16 and 8380417 on i32) | −q < a < q | r ≡ a, 0 ≤ r < q |
//!
//! [`KemCaddqInput`] and [`DsaCaddqInput`] are the two instances of the one generic row pq.caddq.
//!
//! The step "t ← a·q⁻¹ mod R" is arithmetic modulo the word: the truncation of `a` to the word and a wrapping
//! product there are that residue in two's complement, never an overflow being hidden. Every other operation stays
//! inside its word by the ranges above, so a debug build that overflows is a broken bound, not a wrap.

use super::PqArithRefusal;
use crate::integers::{
    PQ_MLDSA_MONT_QINV, PQ_MLDSA_Q, PQ_MLDSA_REDUCE32SHIFT, PQ_MLKEM_BARRETT_SHIFT,
    PQ_MLKEM_BARRETT_V, PQ_MLKEM_MONT_QINV, PQ_MLKEM_Q,
};

// Signed-lane range invariant for ML-KEM (i16) and ML-DSA (i32) moduli.
const _: () = assert!(PQ_MLKEM_Q < (1 << 15) && PQ_MLDSA_Q < (1 << 31));

/// The ML-KEM modulus on the signed lane.
pub const KEM_Q: i16 = PQ_MLKEM_Q as i16;
/// The ML-DSA modulus on the signed lane.
pub const DSA_Q: i32 = PQ_MLDSA_Q as i32;

const fn range_check(a: i64, low: i64, high_exclusive: i64) -> Result<(), PqArithRefusal> {
    if low <= a && a < high_exclusive {
        Ok(())
    } else {
        Err(PqArithRefusal::InputOutOfRange {
            input: a,
            low,
            high_exclusive,
        })
    }
}

/// ML-KEM Montgomery reduction on an input the caller's range lemma admits.
pub(crate) const fn kem_montgomery_raw(a: i32) -> i16 {
    // t = a·q⁻¹ mod 2^16, the signed representative
    let t = (a as i16).wrapping_mul(PQ_MLKEM_MONT_QINV);
    // a − t·q is divisible by 2^16, and |a − t·q| < 2^16·q < 2^31
    ((a - t as i32 * KEM_Q as i32) >> 16) as i16
}

/// An ML-KEM Montgomery input: −2^15·q ≤ a < 2^15·q.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KemMontgomeryInput(i32);

impl KemMontgomeryInput {
    /// The inclusive low end, −2^15·q.
    pub const LOW: i32 = -(1 << 15) * KEM_Q as i32;
    /// The exclusive high end, 2^15·q.
    pub const HIGH_EXCLUSIVE: i32 = (1 << 15) * KEM_Q as i32;

    /// # Errors
    /// [`PqArithRefusal::InputOutOfRange`] outside the half-open range.
    pub const fn new(a: i32) -> Result<Self, PqArithRefusal> {
        match range_check(a as i64, Self::LOW as i64, Self::HIGH_EXCLUSIVE as i64) {
            Ok(()) => Ok(Self(a)),
            Err(e) => Err(e),
        }
    }

    /// r ≡ a·2^−16 (mod q), −q < r < q.
    pub const fn reduce(self) -> i16 {
        kem_montgomery_raw(self.0)
    }
}

/// ML-KEM Barrett reduction of any `i16`: r ≡ a (mod q), |r| ≤ (q − 1)/2.
///
/// The product t·q is formed in `i32`: for |a| near 2^15 the quotient t reaches ±10 and t·q = ±33290 leaves `i16`.
/// Only the result, bounded by (q − 1)/2, is narrowed.
pub const fn kem_barrett(a: i16) -> i16 {
    let v = PQ_MLKEM_BARRETT_V as i32;
    // |v·a| ≤ 20159·2^15 < 2^31
    let t = (v * a as i32 + (1 << (PQ_MLKEM_BARRETT_SHIFT - 1))) >> PQ_MLKEM_BARRETT_SHIFT;
    (a as i32 - t * KEM_Q as i32) as i16
}

/// ML-KEM conditional addition of q on an input the caller's range lemma admits.
pub(crate) const fn kem_caddq_raw(a: i16) -> i16 {
    a + ((a >> 15) & KEM_Q)
}

/// An ML-KEM caddq input: −q < a < q.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KemCaddqInput(i16);

impl KemCaddqInput {
    /// # Errors
    /// [`PqArithRefusal::InputOutOfRange`] outside −q < a < q.
    pub const fn new(a: i16) -> Result<Self, PqArithRefusal> {
        match range_check(a as i64, -(KEM_Q as i64) + 1, KEM_Q as i64) {
            Ok(()) => Ok(Self(a)),
            Err(e) => Err(e),
        }
    }

    /// 0 ≤ r < q, r ≡ a.
    pub const fn reduce(self) -> i16 {
        kem_caddq_raw(self.0)
    }
}

/// ML-DSA Montgomery reduction on an input the caller's range lemma admits.
pub(crate) const fn dsa_montgomery_raw(a: i64) -> i32 {
    // t = (a mod 2^32)·q⁻¹ mod 2^32, the signed representative
    let t = (a as i32).wrapping_mul(PQ_MLDSA_MONT_QINV);
    // a − t·q is divisible by 2^32, and |a − t·q| < 2^32·q < 2^63
    ((a - t as i64 * DSA_Q as i64) >> 32) as i32
}

/// An ML-DSA Montgomery input: −2^31·q ≤ a < 2^31·q.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DsaMontgomeryInput(i64);

impl DsaMontgomeryInput {
    /// The inclusive low end, −2^31·q.
    pub const LOW: i64 = -(1 << 31) * DSA_Q as i64;
    /// The exclusive high end, 2^31·q.
    pub const HIGH_EXCLUSIVE: i64 = (1 << 31) * DSA_Q as i64;

    /// # Errors
    /// [`PqArithRefusal::InputOutOfRange`] outside the half-open range.
    pub const fn new(a: i64) -> Result<Self, PqArithRefusal> {
        match range_check(a, Self::LOW, Self::HIGH_EXCLUSIVE) {
            Ok(()) => Ok(Self(a)),
            Err(e) => Err(e),
        }
    }

    /// r ≡ a·2^−32 (mod q), −q < r < q.
    pub const fn reduce(self) -> i32 {
        dsa_montgomery_raw(self.0)
    }
}

/// ML-DSA reduce32 on an input the caller's range lemma admits.
pub(crate) const fn dsa_reduce32_raw(a: i32) -> i32 {
    // a + 2^22 ≤ 2^31 − 1 by the range, and |t| ≤ 256 so |t·q| < 2^31
    let t = (a + (1 << (PQ_MLDSA_REDUCE32SHIFT - 1))) >> PQ_MLDSA_REDUCE32SHIFT;
    a - t * DSA_Q
}

/// An ML-DSA reduce32 input: a ≤ 2^31 − 2^22 − 1.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DsaReduce32Input(i32);

impl DsaReduce32Input {
    /// The exclusive high end, 2^31 − 2^22.
    pub const HIGH_EXCLUSIVE: i64 = (1 << 31) - (1 << (PQ_MLDSA_REDUCE32SHIFT - 1));

    /// # Errors
    /// [`PqArithRefusal::InputOutOfRange`] when a ≥ 2^31 − 2^22.
    pub const fn new(a: i32) -> Result<Self, PqArithRefusal> {
        match range_check(a as i64, i32::MIN as i64, Self::HIGH_EXCLUSIVE) {
            Ok(()) => Ok(Self(a)),
            Err(e) => Err(e),
        }
    }

    /// r ≡ a (mod q), −6283009 ≤ r ≤ 6283008.
    pub const fn reduce(self) -> i32 {
        dsa_reduce32_raw(self.0)
    }
}

/// ML-DSA conditional addition of q on an input the caller's range lemma admits.
pub(crate) const fn dsa_caddq_raw(a: i32) -> i32 {
    a + ((a >> 31) & DSA_Q)
}

/// An ML-DSA caddq input: −q < a < q.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DsaCaddqInput(i32);

impl DsaCaddqInput {
    /// # Errors
    /// [`PqArithRefusal::InputOutOfRange`] outside −q < a < q.
    pub const fn new(a: i32) -> Result<Self, PqArithRefusal> {
        match range_check(a as i64, -(DSA_Q as i64) + 1, DSA_Q as i64) {
            Ok(()) => Ok(Self(a)),
            Err(e) => Err(e),
        }
    }

    /// 0 ≤ r < q, r ≡ a.
    pub const fn reduce(self) -> i32 {
        dsa_caddq_raw(self.0)
    }
}
