// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: AGPL-3.0-or-later
//! FORMAL-PQ-HYBRID-COMBINER-AND-DOWNGRADE-REFUSAL, the C ABI of the combiner input: `umst_pq_combiner_input` writes
//! exactly K1 ‖ K2 ‖ c1 ‖ c2 ‖ ek1 ‖ ek2 ‖ dom, the bytes `umst_math::crypto::kem::hybrid::combiner_input` gives and
//! the bytes a hand-written specification of the encoding gives, and returns every refusal as its code with nothing
//! written. The codes and profile bytes are written by hand from the contract umst_ffi.h states, never read from the
//! crate. The comparison against the Haskell specification is the correspondence suite's (`FFI.pqTable`, Present).

use umst_constants::integers::PQ_MLKEM_Q;
use umst_ffi::pq::umst_pq_combiner_input;
use umst_math::crypto::kem::checked_key::{SharedKey, UncheckedEncapsKey};
use umst_math::crypto::kem::hybrid::{combiner_input, ClassicalComponent, PqComponent};
use umst_math::crypto::suite::{SuiteId, SuiteProfile};

/// Hand-written lengths (FIPS 203 Table 3 for ML-KEM-768 c1 and ek1; 32 bytes for K1 and each X25519 field, RFC 7748
/// §5 Cited-unopened until PQ-STANDARDS-CITATIONS-OPENED-AT-SOURCE).
const K1: usize = 32;
const X: usize = 32;
const C1: usize = 1088;
const EK1: usize = 1184;
/// The tag of X25519MLKEM768, 0x11EC (RFC 10024 section 7.1).
const TAG: u16 = 0x11ec;
/// The bytes of the domain label, written out.
const LABEL: &[u8] = b"UMST hybrid KEM combiner";
const TOTAL: usize = K1 + X + C1 + X + EK1 + X + 24 + 2;

/// Return codes and profile bytes as umst_ffi.h states them.
const OK: i32 = 0;
const NULL_POINTER: i32 = -1;
const DOWNGRADE: i32 = 3;
const DOMAIN_UNKNOWN: i32 = 4;
const COMPONENT_UNCHECKED: i32 = 5;
const PROFILE_UNJUDGED: i32 = 6;
const KEY_REFUSED: i32 = 7;
const PROFILE_UNKNOWN: i32 = 8;
const OUTPUT_TOO_SMALL: i32 = 9;
const NIST_LEVEL3: u8 = 1;
const CNSA2: u8 = 2;

struct Lcg(u64);

impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0 >> 33
    }

    fn bytes(&mut self, n: usize) -> Vec<u8> {
        (0..n).map(|_| self.next() as u8).collect()
    }

    /// An ML-KEM-768 encapsulation key that passes FIPS 203 §7.2: pairs of coefficients below q packed in 3 bytes
    /// (ByteEncode12, Algorithm 5), then a 32-byte ρ.
    fn ek(&mut self) -> Vec<u8> {
        let mut ek = Vec::with_capacity(EK1);
        for _ in 0..(EK1 - 32) / 3 {
            let a = (self.next() % u64::from(PQ_MLKEM_Q)) as u16;
            let b = (self.next() % u64::from(PQ_MLKEM_Q)) as u16;
            ek.extend_from_slice(&[
                a as u8,
                ((a >> 8) as u8) | ((b as u8 & 0x0f) << 4),
                (b >> 4) as u8,
            ]);
        }
        ek.extend_from_slice(&self.bytes(32));
        ek
    }
}

#[derive(Clone)]
struct Offer {
    k1: Vec<u8>,
    k2: Vec<u8>,
    c1: Vec<u8>,
    c2: Vec<u8>,
    ek1: Vec<u8>,
    ek2: Vec<u8>,
}

impl Offer {
    fn generate(g: &mut Lcg) -> Offer {
        Offer {
            k1: g.bytes(K1),
            k2: g.bytes(X),
            c1: g.bytes(C1),
            c2: g.bytes(X),
            ek1: g.ek(),
            ek2: g.bytes(X),
        }
    }

    fn parts(&self) -> [&[u8]; 6] {
        [&self.k1, &self.k2, &self.c1, &self.c2, &self.ek1, &self.ek2]
    }

    /// The specification: the fields in order, then the label and the tag, big-endian.
    fn spec(&self, tag: u16) -> Vec<u8> {
        [
            &self.k1[..],
            &self.k2,
            &self.c1,
            &self.c2,
            &self.ek1,
            &self.ek2,
            LABEL,
            &tag.to_be_bytes(),
        ]
        .concat()
    }
}

/// The C call with an output buffer of `cap` bytes, pre-filled with 0xee: (code, out, out_len).
fn ffi(profile: u8, tag: u16, o: &Offer, cap: usize) -> (i32, Vec<u8>, usize) {
    let parts = o.parts();
    let ptrs = parts.map(<[u8]>::as_ptr);
    let lens = parts.map(<[u8]>::len);
    let mut out = vec![0xeeu8; cap];
    let mut len = usize::MAX;
    // SAFETY: ptrs and lens hold 6 components that outlive the call; out has cap writable bytes; len is one usize.
    let code = unsafe {
        umst_pq_combiner_input(
            profile,
            tag,
            ptrs.as_ptr(),
            lens.as_ptr(),
            out.as_mut_ptr(),
            cap,
            &mut len,
        )
    };
    (code, out, len)
}

/// A buffer of `n` bytes that no call has written: every byte 0xee.
fn untouched(n: usize) -> Vec<u8> {
    vec![0xee; n]
}

/// The C call with raw pointers, any of which may be null: (code, out_len), out_len usize::MAX when not written or
/// when `with_len` passes a null out_len.
///
/// # Safety
/// Each non-null pointer points to what `umst_pq_combiner_input` reads or writes.
unsafe fn raw(
    ptrs: *const *const u8,
    lens: *const usize,
    out: *mut u8,
    cap: usize,
    with_len: bool,
) -> (i32, usize) {
    let mut len = usize::MAX;
    let lp: *mut usize = if with_len {
        &mut len
    } else {
        std::ptr::null_mut()
    };
    // SAFETY: the caller's guarantee.
    let code = unsafe { umst_pq_combiner_input(NIST_LEVEL3, TAG, ptrs, lens, out, cap, lp) };
    (code, len)
}

#[test]
fn the_c_input_is_the_rust_input_and_the_spec() -> Result<(), String> {
    let mut g = Lcg(0x4359_4252_4944_0001);
    for _ in 0..32 {
        let o = Offer::generate(&mut g);
        assert_eq!(ffi(NIST_LEVEL3, TAG, &o, TOTAL), (OK, o.spec(TAG), TOTAL));
        let mut k1 = [0u8; 32];
        k1.copy_from_slice(&o.k1);
        let k1 = SharedKey::new(k1);
        let ek1 = UncheckedEncapsKey::new(
            umst_math::crypto::kem::checked_key::MlKemSet::MlKem768,
            o.ek1.clone(),
        )
        .promote()
        .map_err(|e| format!("generated ek1 refused: {e:?}"))?;
        let rust = combiner_input(
            SuiteProfile::NistLevel3,
            SuiteId::HybridX25519MlKem768,
            &PqComponent {
                k: &k1,
                c: &o.c1,
                ek: &ek1,
            },
            &ClassicalComponent {
                k: &o.k2,
                c: &o.c2,
                ek: &o.ek2,
            },
        )
        .map_err(|e| format!("offer refused: {e:?}"))?;
        assert_eq!(rust.as_bytes(), o.spec(TAG).as_slice());
    }
    Ok(())
}

#[test]
fn a_larger_buffer_keeps_its_tail_and_a_smaller_one_is_untouched() {
    let o = Offer::generate(&mut Lcg(2));
    let want = [o.spec(TAG), untouched(5)].concat();
    assert_eq!(ffi(NIST_LEVEL3, TAG, &o, TOTAL + 5), (OK, want, TOTAL));
    assert_eq!(
        ffi(NIST_LEVEL3, TAG, &o, TOTAL - 1),
        (OUTPUT_TOO_SMALL, untouched(TOTAL - 1), TOTAL)
    );
}

#[test]
fn every_refusal_is_its_code_and_writes_nothing() {
    let o = Offer::generate(&mut Lcg(3));
    let refused = |profile: u8, tag: u16, o: &Offer, want: i32, what: &str| {
        assert_eq!(
            ffi(profile, tag, o, TOTAL),
            (want, untouched(TOTAL), usize::MAX),
            "{what}"
        );
    };
    let n3 = NIST_LEVEL3;
    // Downgrade: classical-only X25519 (0xF00A), and a suite of another level (SecP384r1MLKEM1024, 0x11ED).
    refused(n3, 0xf00a, &o, DOWNGRADE, "classical-only");
    refused(n3, 0x11ed, &o, DOWNGRADE, "level mismatch");
    // No suite, and a suite with no combiner domain (ML-KEM-768 alone, 0xF001, admitted by the profile).
    refused(n3, 0x0000, &o, DOMAIN_UNKNOWN, "unknown tag");
    refused(n3, 0xf001, &o, DOMAIN_UNKNOWN, "not hybrid");
    // The CNSA 2.0 list is absent; profile bytes 0 and 255 name no profile.
    refused(CNSA2, TAG, &o, PROFILE_UNJUDGED, "cnsa2");
    refused(0, TAG, &o, PROFILE_UNKNOWN, "profile 0");
    refused(255, TAG, &o, PROFILE_UNKNOWN, "profile 255");
    // ek1: a coefficient equal to q (3329 = 0xd01: bytes 0x01, 0x_d), and a short key.
    let mut bad = o.clone();
    bad.ek1[0] = 0x01;
    bad.ek1[1] = (bad.ek1[1] & 0xf0) | 0x0d;
    refused(n3, TAG, &bad, KEY_REFUSED, "ek1 coefficient q");
    let short = Offer {
        ek1: o.ek1[..EK1 - 1].to_vec(),
        ..o.clone()
    };
    refused(n3, TAG, &short, KEY_REFUSED, "ek1 short");
    // Component lengths: K1 short, K2 empty, c1 long, c2 short, ek2 large.
    let cases = [
        (
            "k1 short",
            Offer {
                k1: vec![0; K1 - 1],
                ..o.clone()
            },
        ),
        (
            "k2 empty",
            Offer {
                k2: vec![],
                ..o.clone()
            },
        ),
        (
            "c1 long",
            Offer {
                c1: vec![0; C1 + 1],
                ..o.clone()
            },
        ),
        (
            "c2 short",
            Offer {
                c2: vec![0; X - 1],
                ..o.clone()
            },
        ),
        (
            "ek2 large",
            Offer {
                ek2: vec![0xff; 1 << 16],
                ..o.clone()
            },
        ),
    ];
    for (what, off) in cases {
        refused(n3, TAG, &off, COMPONENT_UNCHECKED, what);
    }
}

#[test]
fn null_pointers_are_refused_and_write_nothing() {
    let o = Offer::generate(&mut Lcg(4));
    let mut out = untouched(TOTAL);
    let parts = o.parts();
    let ptrs = parts.map(<[u8]>::as_ptr);
    let lens = parts.map(<[u8]>::len);
    let mut null_k2 = ptrs;
    null_k2[1] = std::ptr::null();
    let mut empty_lens = lens;
    empty_lens[1] = 0;
    let (p, l, op, nul) = (
        ptrs.as_ptr(),
        lens.as_ptr(),
        out.as_mut_ptr(),
        std::ptr::null_mut(),
    );
    // SAFETY: each call passes a null where the function checks for one, and valid pointers elsewhere.
    unsafe {
        assert_eq!(
            raw(std::ptr::null(), l, op, TOTAL, true),
            (NULL_POINTER, usize::MAX)
        );
        assert_eq!(
            raw(p, std::ptr::null(), op, TOTAL, true),
            (NULL_POINTER, usize::MAX)
        );
        assert_eq!(raw(p, l, op, TOTAL, false), (NULL_POINTER, usize::MAX));
        assert_eq!(raw(p, l, nul, TOTAL, true), (NULL_POINTER, usize::MAX));
        assert_eq!(
            raw(null_k2.as_ptr(), l, op, TOTAL, true),
            (NULL_POINTER, usize::MAX)
        );
        // A null pointer with length 0 is an empty component, refused by its length.
        assert_eq!(
            raw(null_k2.as_ptr(), empty_lens.as_ptr(), op, TOTAL, true),
            (COMPONENT_UNCHECKED, usize::MAX)
        );
        // A null out with out_cap 0 reports the needed length.
        assert_eq!(raw(p, l, nul, 0, true), (OUTPUT_TOO_SMALL, TOTAL));
    }
    assert_eq!(out, untouched(TOTAL));
}
