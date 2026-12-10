// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! ByteEncode12 and ByteDecode12 of FIPS 203 (Algorithms 5 and 6, §4.2.1), the codec of the ML-KEM encapsulation
//! key (FORMAL-PQ-MLKEM-CHECKED-KEY-AND-IMPLICIT-REJECTION, runtime side).
//!
//! - [`byte_encode12`] takes 256 integers modulo q and writes 384 bytes: bit j of coefficient i is bit i·12 + j of
//!   the stream (Algorithm 5), and bit b of the stream is bit b mod 8 of byte ⌊b/8⌋ (BitsToBytes, Algorithm 3). An
//!   input coefficient outside `[0, q)` is outside the algorithm's domain Z_q^256 and is refused by value.
//! - [`byte_decode12`] reads each 12-bit segment (BytesToBits, Algorithm 4) as an integer modulo 2^12 and reduces it
//!   modulo q (Algorithm 6, line 3 with m = q). It is total; it is not one-to-one, because a segment in
//!   `[q, 4096)` and its reduction decode to one coefficient (§4.2.1).
//!
//! The laws the proofs state (pq.mlkem.byte_codec_roundtrip, pq.mlkem.ek_modulus_check_exact):
//! - `byte_decode12(byte_encode12(F)) = F` for every F in Z_q^256;
//! - `byte_encode12(byte_decode12(B)) = B` exactly when every 12-bit segment of B is below q, so the §7.2 modulus
//!   check `test ← ByteEncode12(ByteDecode12(ek[0 : 384k]))` (equation 7.1) is [`first_segment_not_below_q`] and
//!   neither weaker nor stronger.

use super::PqArithRefusal;
use crate::integers::{PQ_MLKEM_N, PQ_MLKEM_Q};

/// The number of coefficients in one polynomial (FIPS 203 §8, n = 256).
pub const COEFFICIENTS: usize = PQ_MLKEM_N as usize;

/// The width of one encoded coefficient, d = 12 (FIPS 203 §4.2.1: 2^12 is the least power of two above q).
pub const SEGMENT_BITS: usize = 12;

/// The length of one encoded polynomial, 32·d = 384 bytes (Algorithm 5, output B ∈ 𝔹^(32d)).
pub const ENCODED12_BYTES: usize = COEFFICIENTS * SEGMENT_BITS / 8;

// d = 12 is the width of the encoding exactly when 2^11 < q < 2^12: every coefficient fits, and none is wasted.
const _: () = assert!((PQ_MLKEM_Q as u32) < (1 << SEGMENT_BITS));
const _: () = assert!((PQ_MLKEM_Q as u32) > (1 << (SEGMENT_BITS - 1)));

/// The low 12 bits of each coefficient, packed by Algorithms 5 and 3. Callers pass coefficients below 2^12.
const fn pack12(f: &[u16; COEFFICIENTS]) -> [u8; ENCODED12_BYTES] {
    let mut out = [0u8; ENCODED12_BYTES];
    let mut i = 0;
    while i < COEFFICIENTS {
        let mut a = f[i];
        let mut j = 0;
        while j < SEGMENT_BITS {
            let bit = (a & 1) as u8;
            let b = i * SEGMENT_BITS + j;
            out[b / 8] |= bit << (b % 8);
            a >>= 1;
            j += 1;
        }
        i += 1;
    }
    out
}

/// The 12-bit segments of `b` as integers modulo 2^12, before any reduction (Algorithm 6, line 3 without `mod m`).
pub const fn twelve_bit_segments(b: &[u8; ENCODED12_BYTES]) -> [u16; COEFFICIENTS] {
    let mut f = [0u16; COEFFICIENTS];
    let mut i = 0;
    while i < COEFFICIENTS {
        let mut v = 0u16;
        let mut j = 0;
        while j < SEGMENT_BITS {
            let bit_index = i * SEGMENT_BITS + j;
            let bit = ((b[bit_index / 8] >> (bit_index % 8)) & 1) as u16;
            v |= bit << j;
            j += 1;
        }
        f[i] = v;
        i += 1;
    }
    f
}

/// ByteEncode12 (FIPS 203 Algorithm 5 with d = 12): the 384-byte encoding of 256 coefficients in `[0, q)`, or the
/// refusal naming the first coefficient outside that range.
pub const fn byte_encode12(
    f: &[u16; COEFFICIENTS],
) -> Result<[u8; ENCODED12_BYTES], PqArithRefusal> {
    let mut i = 0;
    while i < COEFFICIENTS {
        if f[i] >= PQ_MLKEM_Q {
            return Err(PqArithRefusal::CoefficientNotReduced {
                index: i,
                value: f[i] as u32,
                modulus: PQ_MLKEM_Q as u32,
            });
        }
        i += 1;
    }
    Ok(pack12(f))
}

/// ByteDecode12 (FIPS 203 Algorithm 6 with d = 12): each 12-bit segment of `b`, reduced modulo q.
pub const fn byte_decode12(b: &[u8; ENCODED12_BYTES]) -> [u16; COEFFICIENTS] {
    let mut f = twelve_bit_segments(b);
    let mut i = 0;
    while i < COEFFICIENTS {
        f[i] %= PQ_MLKEM_Q;
        i += 1;
    }
    f
}

/// `ByteEncode12(ByteDecode12(b))`, the left side of FIPS 203 equation (7.1). It is total: every decoded
/// coefficient is below q, so the encoding never refuses.
pub const fn reencode12(b: &[u8; ENCODED12_BYTES]) -> [u8; ENCODED12_BYTES] {
    pack12(&byte_decode12(b))
}

/// The index of the first 12-bit segment of `b` that is not below q, or `None` when every segment is below q. By
/// the exactness law this is `None` exactly when `reencode12(b) == *b`.
pub const fn first_segment_not_below_q(b: &[u8; ENCODED12_BYTES]) -> Option<usize> {
    let raw = twelve_bit_segments(b);
    let mut i = 0;
    while i < COEFFICIENTS {
        if raw[i] >= PQ_MLKEM_Q {
            return Some(i);
        }
        i += 1;
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    fn reduced(seed: u32) -> [u16; COEFFICIENTS] {
        let mut f = [0u16; COEFFICIENTS];
        let mut x = seed;
        for c in f.iter_mut() {
            x = x.wrapping_mul(1_103_515_245).wrapping_add(12_345);
            *c = ((x >> 8) % PQ_MLKEM_Q as u32) as u16;
        }
        f
    }

    #[test]
    fn the_bit_order_is_algorithms_5_and_3() {
        let mut f = [0u16; COEFFICIENTS];
        f[0] = 0x001;
        f[1] = 0x002;
        f[2] = 0xABC % PQ_MLKEM_Q;
        let b = byte_encode12(&f).expect("reduced input");
        // f[0] fills byte 0 and the low nibble of byte 1; f[1] the high nibble of byte 1 and byte 2.
        assert_eq!(&b[..3], &[0x01, 0x20, 0x00]);
        let v = f[2];
        assert_eq!(b[3], (v & 0xff) as u8);
        assert_eq!(b[4] & 0x0f, (v >> 8) as u8);
    }

    #[test]
    fn decode_after_encode_is_the_identity_on_reduced_coefficients() {
        for seed in 0..64 {
            let f = reduced(seed);
            let b = byte_encode12(&f).expect("reduced input");
            assert_eq!(byte_decode12(&b), f);
        }
    }

    #[test]
    fn encode_refuses_the_first_coefficient_at_or_above_q() {
        let mut f = reduced(1);
        f[200] = PQ_MLKEM_Q;
        f[201] = u16::MAX;
        assert_eq!(
            byte_encode12(&f),
            Err(PqArithRefusal::CoefficientNotReduced {
                index: 200,
                value: 3329,
                modulus: 3329,
            })
        );
    }
}
