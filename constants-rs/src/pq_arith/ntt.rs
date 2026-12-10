// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! The number-theoretic transforms of FIPS 203 and FIPS 204 on the proved reductions
//! (FORMAL-PQ-NTT-IS-NEGACYCLIC-MULTIPLICATION, runtime side):
//!
//! - ML-KEM (FIPS 203 §4.3, Algorithms 9 to 12): the incomplete NTT onto 128 quotients Z_q[X]/(X² − γ_i) on
//!   16-bit lanes; every product is a Montgomery reduction with a twiddle in Montgomery form, every sum is reduced
//!   by Barrett where the lane bound needs it.
//! - ML-DSA (FIPS 204 §7.5, Algorithms 41, 42 and 45): the complete NTT onto (Z_q)^256 on 32-bit lanes, with
//!   Montgomery products, then reduce32 and caddq to the canonical form.
//!
//! No coefficient is divided: the only operations on coefficients are additions, subtractions, products and the
//! reductions of [`super::reduce`] (pq.timing.reduce_division_free). The functions keep the standards' semantics
//! at their edge (canonical coefficients in `[0, q)` in and out); the Montgomery factors cancel inside.
//!
//! Lane bounds (the content of pq.word.ntt_lanes_in_range), for canonical input:
//! - ML-KEM forward: each of 7 layers adds less than q, so |c| < 8q = 26632 < 2^15, and each Montgomery input is
//!   at most 1664·26632 < 2^15·q.
//! - ML-KEM inverse: sums are Barrett-reduced each layer, differences stay under 2q, products under 1664·2q.
//! - ML-DSA forward: each of 8 layers adds less than q, so |c| < 9q < 2^31 − 2^22 (the reduce32 range).
//! - ML-DSA inverse: sums double each of 8 layers, so |c| ≤ 256·q = 2145386752 < 2^31; each Montgomery input is
//!   at most (q/2)·256q < 2^31·q.
//!
//! A debug build that overflows a lane is a broken bound, never a wrap.

use super::field::{bitrev7, bitrev8, centred, pow_mod};
use super::reduce::{
    dsa_caddq_raw, dsa_montgomery_raw, dsa_reduce32_raw, kem_barrett, kem_caddq_raw,
    kem_montgomery_raw,
};
use super::PqArithRefusal;
use crate::integers::{
    PQ_MLDSA_MONT_R, PQ_MLDSA_MONT_R2, PQ_MLDSA_NTT_SCALE_MONT, PQ_MLDSA_Q, PQ_MLDSA_ZETA,
    PQ_MLKEM_MONT_R, PQ_MLKEM_MONT_R2, PQ_MLKEM_NTT_SCALE_MONT, PQ_MLKEM_Q, PQ_MLKEM_ZETA,
};

/// The polynomial degree of both standards.
pub const N: usize = 256;

/// ζ^e·R mod q, centred: a twiddle in Montgomery form.
const fn mont_form(zeta: u64, e: u64, r: u64, q: u64) -> i64 {
    centred(pow_mod(zeta, e, q) * r % q, q)
}

/// ζ^BitRev7(i)·R mod q (centred), ML-KEM, i in 0..128 (FIPS 203 Algorithms 9 and 10, line 5).
pub const KEM_ZETAS_MONT: [i16; 128] = {
    let mut t = [0i16; 128];
    let mut i = 0;
    while i < 128 {
        let e = bitrev7(i as u8) as u64;
        t[i] = mont_form(
            PQ_MLKEM_ZETA as u64,
            e,
            PQ_MLKEM_MONT_R as u64,
            PQ_MLKEM_Q as u64,
        ) as i16;
        i += 1;
    }
    t
};

/// ζ^(2·BitRev7(i)+1)·R mod q (centred), ML-KEM, i in 0..128 (FIPS 203 Algorithm 11).
pub const KEM_GAMMAS_MONT: [i16; 128] = {
    let mut t = [0i16; 128];
    let mut i = 0;
    while i < 128 {
        let e = 2 * bitrev7(i as u8) as u64 + 1;
        t[i] = mont_form(
            PQ_MLKEM_ZETA as u64,
            e,
            PQ_MLKEM_MONT_R as u64,
            PQ_MLKEM_Q as u64,
        ) as i16;
        i += 1;
    }
    t
};

/// ζ^BitRev8(k)·R mod q (centred), ML-DSA, k in 0..256 (FIPS 204 Algorithms 41 and 42, line 10).
pub const DSA_ZETAS_MONT: [i32; 256] = {
    let mut t = [0i32; 256];
    let mut k = 0;
    while k < 256 {
        let e = bitrev8(k as u8) as u64;
        t[k] = mont_form(
            PQ_MLDSA_ZETA as u64,
            e,
            PQ_MLDSA_MONT_R as u64,
            PQ_MLDSA_Q as u64,
        ) as i32;
        k += 1;
    }
    t
};

/// Strip the Montgomery factor of a twiddle: the plain value ζ^e mod q, in `[0, q)`. For tests and the
/// differential against the standards' tables.
pub const fn kem_plain(t: i16) -> u32 {
    kem_caddq_raw(kem_montgomery_raw(t as i32)) as u32
}

/// As [`kem_plain`], for ML-DSA.
pub const fn dsa_plain(t: i32) -> u32 {
    dsa_caddq_raw(dsa_montgomery_raw(t as i64)) as u32
}

/// 256 coefficients, each a canonical representative in `[0, q)` of its modulus.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Poly<const Q: u32>([u32; N]);

/// An ML-KEM polynomial or NTT representation.
pub type KemPoly = Poly<{ PQ_MLKEM_Q as u32 }>;
/// An ML-DSA polynomial or NTT representation.
pub type DsaPoly = Poly<PQ_MLDSA_Q>;

impl<const Q: u32> Poly<Q> {
    /// # Errors
    /// [`PqArithRefusal::CoefficientNotReduced`] naming the first coefficient outside `[0, q)`.
    pub fn new(coefficients: [u32; N]) -> Result<Self, PqArithRefusal> {
        match coefficients.iter().position(|c| *c >= Q) {
            Some(index) => Err(PqArithRefusal::CoefficientNotReduced {
                index,
                value: coefficients[index],
                modulus: Q,
            }),
            None => Ok(Self(coefficients)),
        }
    }

    /// The coefficients.
    pub const fn coefficients(&self) -> &[u32; N] {
        &self.0
    }
}

/// a·b·R⁻¹ mod q on 16-bit lanes (|a·b| < 2^15·q by the caller's bound).
const fn fqmul(a: i16, b: i16) -> i16 {
    kem_montgomery_raw(a as i32 * b as i32)
}

impl KemPoly {
    fn lanes(&self) -> [i16; N] {
        self.0.map(|c| c as i16)
    }

    fn canonical(lanes: [i16; N]) -> KemPoly {
        // each lane is in (−q, q) here: Barrett output or a Montgomery output
        Poly(lanes.map(|c| kem_caddq_raw(c) as u32))
    }

    /// FIPS 203 Algorithm 9.
    pub fn ntt(&self) -> KemPoly {
        let mut r = self.lanes();
        let mut k = 1;
        let mut len = 128;
        while len >= 2 {
            let mut start = 0;
            while start < N {
                let zeta = KEM_ZETAS_MONT[k];
                k += 1;
                for j in start..start + len {
                    let t = fqmul(zeta, r[j + len]);
                    r[j + len] = r[j] - t;
                    r[j] += t;
                }
                start += 2 * len;
            }
            len /= 2;
        }
        Self::canonical(r.map(kem_barrett))
    }

    /// FIPS 203 Algorithm 10.
    pub fn ntt_inverse(&self) -> KemPoly {
        let mut r = self.lanes();
        let mut k = 127;
        let mut len = 2;
        while len <= 128 {
            let mut start = 0;
            while start < N {
                let zeta = KEM_ZETAS_MONT[k];
                k -= 1;
                for j in start..start + len {
                    let t = r[j];
                    r[j] = kem_barrett(t + r[j + len]);
                    r[j + len] = fqmul(zeta, r[j + len] - t);
                }
                start += 2 * len;
            }
            len *= 2;
        }
        // ·128⁻¹: the scale row carries R, which the Montgomery product removes
        Self::canonical(r.map(|c| fqmul(c, PQ_MLKEM_NTT_SCALE_MONT as i16)))
    }

    /// FIPS 203 Algorithms 11 and 12: the product in T_q of two NTT representations.
    pub fn multiply_ntts(&self, g: &KemPoly) -> KemPoly {
        let (a, b) = (self.lanes(), g.lanes());
        let mut h = [0i16; N];
        for i in 0..128 {
            let (a0, a1, b0, b1) = (a[2 * i], a[2 * i + 1], b[2 * i], b[2 * i + 1]);
            // each fqmul removes one R; the R² factor below restores the plain product
            let c0 = fqmul(a0, b0) + fqmul(fqmul(a1, b1), KEM_GAMMAS_MONT[i]);
            let c1 = fqmul(a0, b1) + fqmul(a1, b0);
            h[2 * i] = fqmul(c0, PQ_MLKEM_MONT_R2 as i16);
            h[2 * i + 1] = fqmul(c1, PQ_MLKEM_MONT_R2 as i16);
        }
        Self::canonical(h)
    }
}

impl DsaPoly {
    fn lanes(&self) -> [i32; N] {
        self.0.map(|c| c as i32)
    }

    fn canonical(lanes: [i32; N]) -> DsaPoly {
        // each lane is in (−q, q) here: reduce32 output or a Montgomery output
        Poly(lanes.map(|c| dsa_caddq_raw(c) as u32))
    }

    /// FIPS 204 Algorithm 41.
    pub fn ntt(&self) -> DsaPoly {
        let mut w = self.lanes();
        let mut m = 0;
        let mut len = 128;
        while len >= 1 {
            let mut start = 0;
            while start < N {
                m += 1;
                let z = DSA_ZETAS_MONT[m] as i64;
                for j in start..start + len {
                    let t = dsa_montgomery_raw(z * w[j + len] as i64);
                    w[j + len] = w[j] - t;
                    w[j] += t;
                }
                start += 2 * len;
            }
            len /= 2;
        }
        Self::canonical(w.map(dsa_reduce32_raw))
    }

    /// FIPS 204 Algorithm 42.
    pub fn ntt_inverse(&self) -> DsaPoly {
        let mut w = self.lanes();
        let mut m = 256;
        let mut len = 1;
        while len < N {
            let mut start = 0;
            while start < N {
                m -= 1;
                let z = -(DSA_ZETAS_MONT[m] as i64);
                for j in start..start + len {
                    let t = w[j];
                    w[j] = t + w[j + len];
                    w[j + len] = dsa_montgomery_raw(z * (t - w[j + len]) as i64);
                }
                start += 2 * len;
            }
            len *= 2;
        }
        // ·256⁻¹: the scale row carries R, which the Montgomery product removes
        let f = PQ_MLDSA_NTT_SCALE_MONT as i64;
        Self::canonical(w.map(|c| dsa_montgomery_raw(f * c as i64)))
    }

    /// FIPS 204 Algorithm 45: the pointwise product in T_q.
    pub fn multiply_ntt(&self, b: &DsaPoly) -> DsaPoly {
        let (a, b) = (self.lanes(), b.lanes());
        let mut c = [0i32; N];
        for i in 0..N {
            let ab = dsa_montgomery_raw(a[i] as i64 * b[i] as i64);
            c[i] = dsa_montgomery_raw(ab as i64 * PQ_MLDSA_MONT_R2 as i64);
        }
        Self::canonical(c)
    }
}
