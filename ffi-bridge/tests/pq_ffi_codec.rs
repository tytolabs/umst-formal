// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: AGPL-3.0-or-later
//! FORMAL-PQ-MLKEM-CHECKED-KEY-AND-IMPLICIT-REJECTION, the C ABI of the 12-bit codec: `umst_pq_byte_encode12` and
//! `umst_pq_byte_decode12` compute `umst_constants::pq_arith::codec` exactly, return their refusals as codes with the
//! refused index, and write nothing on a null pointer. The comparison against the Haskell specification is the
//! correspondence suite's (FFI.pqTable), which the proof lane turns Present.

use umst_constants::integers::PQ_MLKEM_Q;
use umst_constants::pq_arith::codec::{
    byte_decode12, byte_encode12, COEFFICIENTS, ENCODED12_BYTES,
};
use umst_ffi::pq::{umst_pq_byte_decode12, umst_pq_byte_encode12};

fn poly(seed: u64) -> [u16; COEFFICIENTS] {
    let mut x = seed;
    let mut f = [0u16; COEFFICIENTS];
    for c in f.iter_mut() {
        x = x
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        *c = ((x >> 33) % PQ_MLKEM_Q as u64) as u16;
    }
    f
}

fn ffi_encode(f: &[u16; COEFFICIENTS]) -> (i32, [u8; ENCODED12_BYTES], u32) {
    let mut out = [0xeeu8; ENCODED12_BYTES];
    let mut idx = u32::MAX;
    // SAFETY: the arrays have the lengths the function reads and writes.
    let code = unsafe { umst_pq_byte_encode12(f.as_ptr(), out.as_mut_ptr(), &mut idx) };
    (code, out, idx)
}

fn ffi_decode(b: &[u8; ENCODED12_BYTES]) -> (i32, [u16; COEFFICIENTS]) {
    let mut out = [0xeeeeu16; COEFFICIENTS];
    // SAFETY: the arrays have the lengths the function reads and writes.
    let code = unsafe { umst_pq_byte_decode12(b.as_ptr(), out.as_mut_ptr()) };
    (code, out)
}

#[test]
fn the_c_codec_is_the_rust_codec_and_round_trips() {
    for seed in 0..100 {
        let f = poly(seed);
        let (code, b, idx) = ffi_encode(&f);
        assert_eq!(code, 0);
        assert_eq!(idx, u32::MAX, "no refused index on success");
        assert_eq!(Ok(b), byte_encode12(&f));
        let (code, g) = ffi_decode(&b);
        assert_eq!(code, 0);
        assert_eq!(g, f);
        assert_eq!(g, byte_decode12(&b));
    }
    let max = [3328u16; 256];
    let (code, b, _) = ffi_encode(&max);
    assert_eq!(code, 0);
    assert_eq!(ffi_decode(&b).1, max);
}

#[test]
fn decode_is_total_and_reduces_modulo_q() {
    let ones = [0xffu8; 384];
    let (code, f) = ffi_decode(&ones);
    assert_eq!(code, 0);
    assert!(f.iter().all(|&c| c == 4095 % 3329));
    assert_eq!(f, byte_decode12(&ones));
}

#[test]
fn encode_refuses_with_the_first_index_and_writes_no_output() {
    for i in [0usize, 1, 128, 255] {
        for v in [3329u16, 4095, u16::MAX] {
            let mut f = poly(9);
            f[i] = v;
            let (code, out, idx) = ffi_encode(&f);
            assert_eq!(code, 1, "index {i} value {v}");
            assert_eq!(idx as usize, i);
            assert!(out.iter().all(|&b| b == 0xee), "out untouched on a refusal");
        }
    }
}

#[test]
fn a_null_pointer_is_a_code_and_nothing_is_written() {
    let f = poly(3);
    let mut out = [0u8; 384];
    let mut idx = 7u32;
    let mut g = [0u16; 256];
    // SAFETY: every non-null pointer has the length the function reads or writes.
    unsafe {
        assert_eq!(
            umst_pq_byte_encode12(std::ptr::null(), out.as_mut_ptr(), &mut idx),
            -1
        );
        assert_eq!(
            umst_pq_byte_encode12(f.as_ptr(), std::ptr::null_mut(), &mut idx),
            -1
        );
        assert_eq!(
            umst_pq_byte_encode12(f.as_ptr(), out.as_mut_ptr(), std::ptr::null_mut()),
            -1
        );
        assert_eq!(
            umst_pq_byte_decode12(std::ptr::null(), g.as_mut_ptr()),
            -1
        );
        assert_eq!(
            umst_pq_byte_decode12(out.as_ptr(), std::ptr::null_mut()),
            -1
        );
    }
    assert!(out.iter().all(|&b| b == 0));
    assert_eq!(idx, 7);
    assert!(g.iter().all(|&c| c == 0));
}
