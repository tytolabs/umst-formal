// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: AGPL-3.0-or-later
//! The PQ slot of the Rust-against-Haskell differential (FORMAL-FFI-DIFFERENTIAL-RUNS-IN-PREFLIGHT-AND-CI).
//!
//! One table names the PQ functions this library exports for the Haskell specification to be compared against:
//! [`PQ_TABLE`] in Rust and [`umst_ffi_pq_table`] in C, both written by one macro so they cannot drift. Haskell's
//! `FFI.pqTable` lists every PQ function as `Present` (a foreign import, its spec function and a generator over the
//! proved input range) or `Absent` naming the cell that adds it; the correspondence suite prints its Present names
//! and `tests/pq_ffi_table.rs` requires them to equal this table.
//!
//! The arithmetic itself lives in umst-constants (`pq_arith`), the path dependency of this crate, so the
//! differential tests the working tree. The cells that add rows here: FORMAL-PQ-MODULAR-REDUCTION-BOUNDS (the
//! reductions), FORMAL-PQ-NTT-IS-NEGACYCLIC-MULTIPLICATION (the transforms) and
//! FORMAL-PQ-MLKEM-CHECKED-KEY-AND-IMPLICIT-REJECTION (the 12-bit codec). The codec symbols are exported here; they
//! join [`PQ_TABLE`] in the same change that turns their Haskell rows Present, so the two tables never differ.
//!
//! FORMAL-PQ-HYBRID-COMBINER-AND-DOWNGRADE-REFUSAL adds [`umst_pq_combiner_input`], the combiner input of
//! `umst_math::crypto::kem::hybrid` over the C ABI, and its row is Present on both sides: Haskell's `FFI.pqTable`
//! compares it with the specification of the encoding (K1 ‖ K2 ‖ c1 ‖ c2 ‖ ek1 ‖ ek2 ‖ dom) and of its refusals.

use std::os::raw::c_char;
use umst_constants::pq_arith::codec::{
    byte_decode12, byte_encode12, COEFFICIENTS, ENCODED12_BYTES,
};
use umst_constants::pq_arith::PqArithRefusal;
use umst_math::crypto::kem::checked_key::{SharedKey, UncheckedEncapsKey, SYM_BYTES};
use umst_math::crypto::kem::hybrid::{
    admit_offer, combiner_input, layout, offer_from_tag, ClassicalComponent, ComponentFault, Field,
    HybridRefusal, PqComponent,
};
use umst_math::crypto::suite::SuiteProfile;

macro_rules! pq_table {
    ($($name:literal),* $(,)?) => {
        /// The Present PQ functions, by exported C symbol name.
        pub const PQ_TABLE: &[&str] = &[$($name),*];
        /// The same names, one per line, NUL-terminated.
        const PQ_TABLE_C: &str = concat!($($name, "\n",)* "\0");
    };
}

pq_table!["umst_pq_combiner_input"];

/// `umst_pq_byte_encode12` succeeded.
pub const UMST_PQ_OK: i32 = 0;
/// A pointer argument was null; nothing was written.
pub const UMST_PQ_NULL_POINTER: i32 = -1;
/// A coefficient is not below q (FIPS 203 Algorithm 5 takes Z_q^256); its index is written to `refused_index`.
pub const UMST_PQ_COEFFICIENT_NOT_REDUCED: i32 = 1;
/// A reduction input outside its stated range; `byte_encode12` never returns it, and it is passed on, not renamed.
pub const UMST_PQ_INPUT_OUT_OF_RANGE: i32 = 2;

/// ByteEncode12 (FIPS 203 Algorithm 5, d = 12) over the C ABI, by `umst_constants::pq_arith::codec::byte_encode12`
/// (FORMAL-PQ-MLKEM-CHECKED-KEY-AND-IMPLICIT-REJECTION). Returns [`UMST_PQ_OK`] with 384 bytes in `out`,
/// [`UMST_PQ_COEFFICIENT_NOT_REDUCED`] with the first refused index in `refused_index` and `out` untouched, or
/// [`UMST_PQ_NULL_POINTER`].
///
/// # Safety
/// `coeffs` points to 256 readable `u16`, `out` to 384 writable bytes and `refused_index` to one writable `u32`, each
/// when non-null.
#[must_use]
#[no_mangle]
pub unsafe extern "C" fn umst_pq_byte_encode12(
    coeffs: *const u16,
    out: *mut u8,
    refused_index: *mut u32,
) -> i32 {
    if coeffs.is_null() || out.is_null() || refused_index.is_null() {
        return UMST_PQ_NULL_POINTER;
    }
    // SAFETY: non-null, and the caller guarantees COEFFICIENTS readable elements behind `coeffs`.
    let f = unsafe { &*coeffs.cast::<[u16; COEFFICIENTS]>() };
    match byte_encode12(f) {
        Ok(b) => {
            // SAFETY: non-null, and the caller guarantees ENCODED12_BYTES writable bytes behind `out`.
            unsafe { out.cast::<[u8; ENCODED12_BYTES]>().write(b) };
            UMST_PQ_OK
        }
        Err(PqArithRefusal::CoefficientNotReduced { index, .. }) => {
            // SAFETY: non-null, and the caller guarantees one writable u32. index < 256 fits.
            unsafe { refused_index.write(index as u32) };
            UMST_PQ_COEFFICIENT_NOT_REDUCED
        }
        Err(PqArithRefusal::InputOutOfRange { .. }) => UMST_PQ_INPUT_OUT_OF_RANGE,
    }
}

/// ByteDecode12 (FIPS 203 Algorithm 6, d = 12) over the C ABI: 256 coefficients in `[0, q)` into `out`. Total on
/// bytes; returns [`UMST_PQ_OK`] or [`UMST_PQ_NULL_POINTER`].
///
/// # Safety
/// `bytes` points to 384 readable bytes and `out` to 256 writable `u16`, each when non-null.
#[must_use]
#[no_mangle]
pub unsafe extern "C" fn umst_pq_byte_decode12(bytes: *const u8, out: *mut u16) -> i32 {
    if bytes.is_null() || out.is_null() {
        return UMST_PQ_NULL_POINTER;
    }
    // SAFETY: non-null, and the caller guarantees ENCODED12_BYTES readable bytes behind `bytes`.
    let b = unsafe { &*bytes.cast::<[u8; ENCODED12_BYTES]>() };
    // SAFETY: non-null, and the caller guarantees COEFFICIENTS writable elements behind `out`.
    unsafe { out.cast::<[u16; COEFFICIENTS]>().write(byte_decode12(b)) };
    UMST_PQ_OK
}

/// The offer is not admitted by the required profile (`HybridRefusal::Downgrade`).
pub const UMST_PQ_HYBRID_DOWNGRADE: i32 = 3;
/// The tag names no suite, or the suite has no combiner domain (`HybridRefusal::DomainUnknown`).
pub const UMST_PQ_HYBRID_DOMAIN_UNKNOWN: i32 = 4;
/// A component is not of the length the suite fixes, K1 included (`HybridRefusal::ComponentUnchecked`).
pub const UMST_PQ_HYBRID_COMPONENT_UNCHECKED: i32 = 5;
/// The profile's list is a typed absence, so it judges no offer (`HybridRefusal::ProfileUnjudged`).
pub const UMST_PQ_HYBRID_PROFILE_UNJUDGED: i32 = 6;
/// ek1 fails the FIPS 203 §7.2 check (type or modulus) for the suite's ML-KEM set.
pub const UMST_PQ_HYBRID_KEY_REFUSED: i32 = 7;
/// The profile byte names no profile.
pub const UMST_PQ_PROFILE_UNKNOWN: i32 = 8;
/// `out_cap` is below the input length, which is written to `out_len`; `out` is untouched.
pub const UMST_PQ_OUTPUT_TOO_SMALL: i32 = 9;
/// The hash module refused (`HybridRefusal::Hash`); `combiner_input` computes no hash, so the input never returns it.
pub const UMST_PQ_HYBRID_HASH_REFUSED: i32 = 10;

/// The profile byte of the NIST level-3 profile (Policy: a C ABI naming choice; 0 names no profile).
pub const UMST_PQ_PROFILE_NIST_LEVEL3: u8 = 1;
/// The profile byte of the CNSA 2.0 profile, whose list is a typed absence.
pub const UMST_PQ_PROFILE_CNSA2: u8 = 2;

/// Why the C ABI combiner input is refused: the combiner's refusals, the §7.2 key check, and the ABI's own.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PqCombinerRefusal {
    /// The profile byte names no profile.
    ProfileUnknown(u8),
    /// ek1 fails the FIPS 203 §7.2 check.
    KeyRefused,
    /// The combiner's refusal.
    Hybrid(HybridRefusal),
}

impl PqCombinerRefusal {
    /// The C return code.
    const fn code(self) -> i32 {
        match self {
            Self::ProfileUnknown(_) => UMST_PQ_PROFILE_UNKNOWN,
            Self::KeyRefused => UMST_PQ_HYBRID_KEY_REFUSED,
            Self::Hybrid(HybridRefusal::Downgrade { .. }) => UMST_PQ_HYBRID_DOWNGRADE,
            Self::Hybrid(HybridRefusal::DomainUnknown { .. }) => UMST_PQ_HYBRID_DOMAIN_UNKNOWN,
            Self::Hybrid(HybridRefusal::ComponentUnchecked { .. }) => {
                UMST_PQ_HYBRID_COMPONENT_UNCHECKED
            }
            Self::Hybrid(HybridRefusal::ProfileUnjudged(_)) => UMST_PQ_HYBRID_PROFILE_UNJUDGED,
            Self::Hybrid(HybridRefusal::Hash(_)) => UMST_PQ_HYBRID_HASH_REFUSED,
        }
    }
}

/// The profile a byte names.
///
/// # Errors
/// [`PqCombinerRefusal::ProfileUnknown`] for any byte but [`UMST_PQ_PROFILE_NIST_LEVEL3`] and [`UMST_PQ_PROFILE_CNSA2`].
const fn profile_from_byte(b: u8) -> Result<SuiteProfile, PqCombinerRefusal> {
    match b {
        UMST_PQ_PROFILE_NIST_LEVEL3 => Ok(SuiteProfile::NistLevel3),
        UMST_PQ_PROFILE_CNSA2 => Ok(SuiteProfile::Cnsa2),
        other => Err(PqCombinerRefusal::ProfileUnknown(other)),
    }
}

/// The components of one offer as bytes, in the combiner's field order.
#[derive(Clone, Copy, Debug)]
struct CombinerBytes<'a> {
    /// K1, 32 bytes.
    k1: &'a [u8],
    /// K2.
    k2: &'a [u8],
    /// c1.
    c1: &'a [u8],
    /// c2.
    c2: &'a [u8],
    /// ek1, unchecked: the §7.2 check runs here.
    ek1: &'a [u8],
    /// ek2.
    ek2: &'a [u8],
}

/// The combiner input of an offer given as bytes, in the order of `combine`'s refusals: the profile byte, the tag,
/// the downgrade gate, the layout, then the §7.2 check of ek1 for the layout's set, then the component checks and
/// the encoding of `umst_math::crypto::kem::hybrid::combiner_input`.
///
/// # Errors
/// The first refusal, as a [`PqCombinerRefusal`].
fn combiner_input_bytes(
    profile: u8,
    suite_tag: u16,
    b: &CombinerBytes<'_>,
) -> Result<Vec<u8>, PqCombinerRefusal> {
    let required = profile_from_byte(profile)?;
    let offered = offer_from_tag(suite_tag)
        .and_then(|s| admit_offer(required, s))
        .map_err(PqCombinerRefusal::Hybrid)?;
    let l = layout(offered).map_err(PqCombinerRefusal::Hybrid)?;
    let k1: [u8; SYM_BYTES] = b.k1.try_into().map_err(|_| {
        PqCombinerRefusal::Hybrid(HybridRefusal::ComponentUnchecked {
            component: Field::K1,
            fault: ComponentFault::Length {
                expected: SYM_BYTES,
                got: b.k1.len(),
            },
        })
    })?;
    let ek1 = UncheckedEncapsKey::new(l.pq_set(), b.ek1.to_vec())
        .promote()
        .map_err(|_| PqCombinerRefusal::KeyRefused)?;
    let k1 = SharedKey::new(k1);
    let pq = PqComponent {
        k: &k1,
        c: b.c1,
        ek: &ek1,
    };
    let classical = ClassicalComponent {
        k: b.k2,
        c: b.c2,
        ek: b.ek2,
    };
    combiner_input(required, offered, &pq, &classical)
        .map(|i| i.as_bytes().to_vec())
        .map_err(PqCombinerRefusal::Hybrid)
}

/// A slice from a C pointer and length; a null pointer with length 0 is the empty slice, and with any other length
/// no slice.
///
/// # Safety
/// When non-null, `p` points to `len` readable bytes.
unsafe fn slice<'a>(p: *const u8, len: usize) -> Option<&'a [u8]> {
    if p.is_null() {
        (len == 0).then_some(&[][..])
    } else {
        // SAFETY: non-null, and the caller guarantees `len` readable bytes behind `p`.
        Some(unsafe { core::slice::from_raw_parts(p, len) })
    }
}

/// The number of components of an offer: K1, K2, c1, c2, ek1, ek2.
pub const UMST_PQ_COMBINER_COMPONENTS: usize = 6;

/// The hybrid combiner input K1 ‖ K2 ‖ c1 ‖ c2 ‖ ek1 ‖ ek2 ‖ dom over the C ABI
/// (FORMAL-PQ-HYBRID-COMBINER-AND-DOWNGRADE-REFUSAL). `ptrs` and `lens` hold the six components in that order (ek1
/// unchecked: the FIPS 203 §7.2 check runs here). Returns [`UMST_PQ_OK`] with the input in `out` and its length in
/// `out_len`; [`UMST_PQ_OUTPUT_TOO_SMALL`] with the needed length in `out_len` and `out` untouched; a refusal code with
/// nothing written; or [`UMST_PQ_NULL_POINTER`] when `ptrs`, `lens` or `out_len` is null, `out` is null with a
/// non-zero `out_cap`, or a component pointer is null with a non-zero length (a null pointer with length 0 is an
/// empty component).
///
/// # Safety
/// `ptrs` and `lens`, when non-null, point to [`UMST_PQ_COMBINER_COMPONENTS`] readable elements, and each component
/// pointer, when non-null, to its length in readable bytes; `out`, when non-null, to `out_cap` writable bytes;
/// `out_len` to one writable `usize`.
#[must_use]
#[no_mangle]
pub unsafe extern "C" fn umst_pq_combiner_input(
    profile: u8,
    suite_tag: u16,
    ptrs: *const *const u8,
    lens: *const usize,
    out: *mut u8,
    out_cap: usize,
    out_len: *mut usize,
) -> i32 {
    if ptrs.is_null() || lens.is_null() || out_len.is_null() || (out.is_null() && out_cap != 0) {
        return UMST_PQ_NULL_POINTER;
    }
    // SAFETY: non-null, and the caller guarantees UMST_PQ_COMBINER_COMPONENTS readable elements behind each.
    let (p, n) = unsafe {
        (
            ptrs.cast::<[*const u8; UMST_PQ_COMBINER_COMPONENTS]>()
                .read(),
            lens.cast::<[usize; UMST_PQ_COMBINER_COMPONENTS]>().read(),
        )
    };
    // SAFETY: the caller's guarantee for each component pointer and length.
    let parts = unsafe {
        (
            slice(p[0], n[0]),
            slice(p[1], n[1]),
            slice(p[2], n[2]),
            slice(p[3], n[3]),
            slice(p[4], n[4]),
            slice(p[5], n[5]),
        )
    };
    let (Some(k1), Some(k2), Some(c1), Some(c2), Some(ek1), Some(ek2)) = parts else {
        return UMST_PQ_NULL_POINTER;
    };
    let bytes = CombinerBytes {
        k1,
        k2,
        c1,
        c2,
        ek1,
        ek2,
    };
    match combiner_input_bytes(profile, suite_tag, &bytes) {
        Ok(input) => {
            // SAFETY: non-null, one writable usize.
            unsafe { out_len.write(input.len()) };
            if input.len() > out_cap {
                return UMST_PQ_OUTPUT_TOO_SMALL;
            }
            // SAFETY: input.len() <= out_cap writable bytes behind `out`, non-null since out_cap >= input.len() > 0
            // (dom alone is non-empty).
            unsafe { core::ptr::copy_nonoverlapping(input.as_ptr(), out, input.len()) };
            UMST_PQ_OK
        }
        Err(r) => r.code(),
    }
}

/// Validate modular-reduction input bounds over the C ABI (wired to `umst_constants::pq_arith::reduce`).
#[must_use]
#[no_mangle]
pub extern "C" fn umst_pq_reduce_bounds_ok(
    kem_mont: i32,
    kem_caddq: i16,
    dsa_mont: i64,
    dsa_r32: i32,
    dsa_caddq: i32,
) -> i32 {
    use umst_constants::pq_arith::reduce::{
        DsaCaddqInput, DsaMontgomeryInput, DsaReduce32Input, KemCaddqInput, KemMontgomeryInput,
    };
    if KemMontgomeryInput::new(kem_mont).is_err()
        || KemCaddqInput::new(kem_caddq).is_err()
        || DsaMontgomeryInput::new(dsa_mont).is_err()
        || DsaReduce32Input::new(dsa_r32).is_err()
        || DsaCaddqInput::new(dsa_caddq).is_err()
    {
        return UMST_PQ_INPUT_OUT_OF_RANGE;
    }
    UMST_PQ_OK
}

/// The Present PQ functions, one exported symbol name per line (an empty string when none is Present yet).
/// The returned pointer is to a static NUL-terminated string; the caller never frees it.
#[no_mangle]
pub extern "C" fn umst_ffi_pq_table() -> *const c_char {
    PQ_TABLE_C.as_ptr().cast()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_c_table_is_the_rust_table() {
        let c = PQ_TABLE_C.strip_suffix('\0').expect("NUL-terminated");
        let names: Vec<&str> = c.lines().collect();
        assert_eq!(names, PQ_TABLE);
        assert!(!c.contains('\0'), "one terminator only");
    }
}
