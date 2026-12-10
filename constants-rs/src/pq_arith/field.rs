// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! The two prime fields and their roots of unity (FORMAL-PQ-PRIME-FIELDS-AND-ROOTS, runtime side).
//!
//! - Primality by the certificate the proofs check (pq.td_check_sound): trial division by every d in [2, b] with
//!   b = ⌊√q⌋, so q < (b + 1)²; b = 57 for 3329 and b = 2894 for 8380417.
//! - The roots in the form the NTT proofs consume: ζ^(n/2) ≡ −1 (mod q) with n a power of two, which makes ζ a
//!   primitive n-th root (pq.mlkem_zeta_primitive_256, pq.mldsa_zeta_primitive_512).
//!
//! Each fact is re-checked by a `const` assertion over the generated rows: a table change that breaks one stops
//! the build.

use crate::integers::{PQ_MLDSA_Q, PQ_MLDSA_ZETA, PQ_MLKEM_Q, PQ_MLKEM_ZETA};

/// `b^e mod m` by repeated squaring in `u128`, exact for every `u64` input with `m > 0`.
pub const fn pow_mod(b: u64, mut e: u64, m: u64) -> u64 {
    let m = m as u128;
    let mut acc = 1 % m;
    let mut b = b as u128 % m;
    while e > 0 {
        if e & 1 == 1 {
            acc = acc * b % m;
        }
        b = b * b % m;
        e >>= 1;
    }
    acc as u64
}

/// ⌊√n⌋, by Newton's iteration in `u128` (no step overflows for any `u64`).
pub const fn isqrt(n: u64) -> u64 {
    if n < 2 {
        return n;
    }
    let n = n as u128;
    let mut x = n;
    let mut y = x.div_ceil(2);
    while y < x {
        x = y;
        y = (x + n / x) / 2;
    }
    x as u64
}

/// The trial-division certificate of pq.td_check_sound: no d in [2, b] divides q.
pub const fn td_check(q: u64, b: u64) -> bool {
    let mut d = 2;
    while d <= b {
        if q.is_multiple_of(d) {
            return false;
        }
        d += 1;
    }
    true
}

/// The certificate's side condition: b is large enough, q < (b + 1)², and q ≥ 2.
pub const fn td_bound_covers(q: u64, b: u64) -> bool {
    q >= 2 && q < (b + 1) * (b + 1)
}

/// The certificate bound the proofs use for the ML-KEM modulus, ⌊√q⌋.
pub const MLKEM_TD_BOUND: u64 = isqrt(PQ_MLKEM_Q as u64);
/// The certificate bound the proofs use for the ML-DSA modulus, ⌊√q⌋.
pub const MLDSA_TD_BOUND: u64 = isqrt(PQ_MLDSA_Q as u64);

const _: () = assert!(td_bound_covers(PQ_MLKEM_Q as u64, MLKEM_TD_BOUND));
const _: () = assert!(td_check(PQ_MLKEM_Q as u64, MLKEM_TD_BOUND));
const _: () = assert!(td_bound_covers(PQ_MLDSA_Q as u64, MLDSA_TD_BOUND));
const _: () = assert!(td_check(PQ_MLDSA_Q as u64, MLDSA_TD_BOUND));

/// ζ^(n/2) ≡ −1 (mod q): with n = 2^k this makes ζ a primitive n-th root of unity.
pub const fn half_power_is_minus_one(zeta: u64, n: u64, q: u64) -> bool {
    pow_mod(zeta, n / 2, q) == q - 1
}

// ML-KEM's ζ has order 256 = n, ML-DSA's has order 512 = 2n.
const _: () = assert!(half_power_is_minus_one(
    PQ_MLKEM_ZETA as u64,
    256,
    PQ_MLKEM_Q as u64
));
const _: () = assert!(half_power_is_minus_one(
    PQ_MLDSA_ZETA as u64,
    512,
    PQ_MLDSA_Q as u64
));
const _: () = assert!((PQ_MLKEM_Q as u64 - 1).is_multiple_of(256));
const _: () = assert!((PQ_MLDSA_Q as u64 - 1).is_multiple_of(512));

/// Bit reversal of a seven-bit integer (FIPS 203 §2.3).
pub const fn bitrev7(r: u8) -> u8 {
    (r & 0x7f).reverse_bits() >> 1
}

/// Bit reversal of an eight-bit integer (FIPS 204 Algorithm 43).
pub const fn bitrev8(r: u8) -> u8 {
    r.reverse_bits()
}

/// The representative of `x mod q` in `[−⌊q/2⌋, ⌊q/2⌋]`.
pub const fn centred(x: u64, q: u64) -> i64 {
    let r = (x % q) as i64;
    if r > (q / 2) as i64 {
        r - q as i64
    } else {
        r
    }
}
