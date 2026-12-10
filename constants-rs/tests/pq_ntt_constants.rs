// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! FORMAL-PQ-NTT-IS-NEGACYCLIC-MULTIPLICATION, the pinned side:
//!
//! - pins: the Montgomery-form twiddles computed from the pinned ζ, stripped of R, equal the tables FIPS 203
//!   Appendix A and FIPS 204 Appendix B print (embedded below from the PDFs opened 7 Dec 2026); the scale rows
//!   equal their derivations;
//! - differential: NTT⁻¹(NTT(a) ∘ NTT(b)) equals a schoolbook product in Z_q[X]/(X^256 + 1) computed with `%`
//!   (the canonical form, kept here as the test oracle only), and NTT⁻¹(NTT(a)) = a, on seeded generated inputs,
//!   the unit vectors X^i and the all-(q − 1) polynomial (the lane-bound extreme);
//! - typing: a coefficient outside [0, q) is refused by index.
//!
//! Not here, as typed absences: the differential against the Haskell specification (Haskell/UMST/Crypto/PQNtt.hs,
//! through ffi-bridge/tests/pq_ffi_ntt.rs once FORMAL-FFI-DIFFERENTIAL-RUNS-IN-PREFLIGHT-AND-CI lands); ACVP vectors
//! belong to URGE-CRYPTO-DIFFERENTIAL-AARCH64.

use umst_constants::integers::{
    PQ_MLDSA_NTT_SCALE, PQ_MLDSA_NTT_SCALE_MONT, PQ_MLDSA_Q, PQ_MLKEM_NTT_SCALE,
    PQ_MLKEM_NTT_SCALE_MONT, PQ_MLKEM_Q,
};
use umst_constants::pq_arith::ntt::{
    dsa_plain, kem_plain, DsaPoly, KemPoly, DSA_ZETAS_MONT, KEM_GAMMAS_MONT, KEM_ZETAS_MONT, N,
};
use umst_constants::pq_arith::PqArithRefusal;

/// FIPS 203 (13 Aug 2024) Appendix A, p.44: zeta^BitRev7(i) mod q, i = 0..127; PDF sha256 ffe1f12f32a7e44ec9fdebbf400cda843a40b506dee676725234dc6f7923b6cac.
/// extracted with pdftotext -layout from the PDF fetched 2026-12-07 at nvlpubs.nist.gov; one value per line.
const FIPS203_APPENDIX_A_ZETAS: [i64; 128] = [
    1, 1729, 2580, 3289, 2642, 630, 1897, 848, 1062, 1919, 193, 797, 2786, 3260, 569, 1746, 296,
    2447, 1339, 1476, 3046, 56, 2240, 1333, 1426, 2094, 535, 2882, 2393, 2879, 1974, 821, 289, 331,
    3253, 1756, 1197, 2304, 2277, 2055, 650, 1977, 2513, 632, 2865, 33, 1320, 1915, 2319, 1435,
    807, 452, 1438, 2868, 1534, 2402, 2647, 2617, 1481, 648, 2474, 3110, 1227, 910, 17, 2761, 583,
    2649, 1637, 723, 2288, 1100, 1409, 2662, 3281, 233, 756, 2156, 3015, 3050, 1703, 1651, 2789,
    1789, 1847, 952, 1461, 2687, 939, 2308, 2437, 2388, 733, 2337, 268, 641, 1584, 2298, 2037,
    3220, 375, 2549, 2090, 1645, 1063, 319, 2773, 757, 2099, 561, 2466, 2594, 2804, 1092, 403,
    1026, 1143, 2150, 2775, 886, 1722, 1212, 1874, 1029, 2110, 2935, 885, 2154,
];
/// FIPS 203 (13 Aug 2024) Appendix A, p.45: zeta^(2*BitRev7(i)+1) mod q, i = 0..127, printed as signed representatives; PDF sha256 ffe1f12f32a7e44ec9fdebbf400cda843a40b506dee676725234dc6f7923b6cac.
/// extracted with pdftotext -layout from the PDF fetched 2026-12-07 at nvlpubs.nist.gov; one value per line.
const FIPS203_APPENDIX_A_GAMMAS: [i64; 128] = [
    17, -17, 2761, -2761, 583, -583, 2649, -2649, 1637, -1637, 723, -723, 2288, -2288, 1100, -1100,
    1409, -1409, 2662, -2662, 3281, -3281, 233, -233, 756, -756, 2156, -2156, 3015, -3015, 3050,
    -3050, 1703, -1703, 1651, -1651, 2789, -2789, 1789, -1789, 1847, -1847, 952, -952, 1461, -1461,
    2687, -2687, 939, -939, 2308, -2308, 2437, -2437, 2388, -2388, 733, -733, 2337, -2337, 268,
    -268, 641, -641, 1584, -1584, 2298, -2298, 2037, -2037, 3220, -3220, 375, -375, 2549, -2549,
    2090, -2090, 1645, -1645, 1063, -1063, 319, -319, 2773, -2773, 757, -757, 2099, -2099, 561,
    -561, 2466, -2466, 2594, -2594, 2804, -2804, 1092, -1092, 403, -403, 1026, -1026, 1143, -1143,
    2150, -2150, 2775, -2775, 886, -886, 1722, -1722, 1212, -1212, 1874, -1874, 1029, -1029, 2110,
    -2110, 2935, -2935, 885, -885, 2154, -2154,
];
/// FIPS 204 (13 Aug 2024) Appendix B, p.51: zetas[k] = zeta^BitRev8(k) mod q, k = 1..255 (zetas[0] printed as 0, unused); PDF sha256 57239b9f84c03227eda3ca0991204dc7764c79af9ce2e6824eda774918d46b6b.
/// extracted with pdftotext -layout from the PDF fetched 2026-12-07 at nvlpubs.nist.gov; one value per line.
const FIPS204_APPENDIX_B_ZETAS: [i64; 256] = [
    0, 4808194, 3765607, 3761513, 5178923, 5496691, 5234739, 5178987, 7778734, 3542485, 2682288,
    2129892, 3764867, 7375178, 557458, 7159240, 5010068, 4317364, 2663378, 6705802, 4855975,
    7946292, 676590, 7044481, 5152541, 1714295, 2453983, 1460718, 7737789, 4795319, 2815639,
    2283733, 3602218, 3182878, 2740543, 4793971, 5269599, 2101410, 3704823, 1159875, 394148,
    928749, 1095468, 4874037, 2071829, 4361428, 3241972, 2156050, 3415069, 1759347, 7562881,
    4805951, 3756790, 6444618, 6663429, 4430364, 5483103, 3192354, 556856, 3870317, 2917338,
    1853806, 3345963, 1858416, 3073009, 1277625, 5744944, 3852015, 4183372, 5157610, 5258977,
    8106357, 2508980, 2028118, 1937570, 4564692, 2811291, 5396636, 7270901, 4158088, 1528066,
    482649, 1148858, 5418153, 7814814, 169688, 2462444, 5046034, 4213992, 4892034, 1987814,
    5183169, 1736313, 235407, 5130263, 3258457, 5801164, 1787943, 5989328, 6125690, 3482206,
    4197502, 7080401, 6018354, 7062739, 2461387, 3035980, 621164, 3901472, 7153756, 2925816,
    3374250, 1356448, 5604662, 2683270, 5601629, 4912752, 2312838, 7727142, 7921254, 348812,
    8052569, 1011223, 6026202, 4561790, 6458164, 6143691, 1744507, 1753, 6444997, 5720892, 6924527,
    2660408, 6600190, 8321269, 2772600, 1182243, 87208, 636927, 4415111, 4423672, 6084020, 5095502,
    4663471, 8352605, 822541, 1009365, 5926272, 6400920, 1596822, 4423473, 4620952, 6695264,
    4969849, 2678278, 4611469, 4829411, 635956, 8129971, 5925040, 4234153, 6607829, 2192938,
    6653329, 2387513, 4768667, 8111961, 5199961, 3747250, 2296099, 1239911, 4541938, 3195676,
    2642980, 1254190, 8368000, 2998219, 141835, 8291116, 2513018, 7025525, 613238, 7070156,
    6161950, 7921677, 6458423, 4040196, 4908348, 2039144, 6500539, 7561656, 6201452, 6757063,
    2105286, 6006015, 6346610, 586241, 7200804, 527981, 5637006, 6903432, 1994046, 2491325,
    6987258, 507927, 7192532, 7655613, 6545891, 5346675, 8041997, 2647994, 3009748, 5767564,
    4148469, 749577, 4357667, 3980599, 2569011, 6764887, 1723229, 1665318, 2028038, 1163598,
    5011144, 3994671, 8368538, 7009900, 3020393, 3363542, 214880, 545376, 7609976, 3105558,
    7277073, 508145, 7826699, 860144, 3430436, 140244, 6866265, 6195333, 3123762, 2358373, 6187330,
    5365997, 6663603, 2926054, 7987710, 8077412, 3531229, 4405932, 4606686, 1900052, 7598542,
    1054478, 7648983,
];

#[test]
fn the_twiddles_equal_the_standards_tables() {
    let qk = i64::from(PQ_MLKEM_Q);
    for i in 0..128 {
        assert_eq!(
            i64::from(kem_plain(KEM_ZETAS_MONT[i])),
            FIPS203_APPENDIX_A_ZETAS[i],
            "ζ^BitRev7({i})"
        );
        assert_eq!(
            i64::from(kem_plain(KEM_GAMMAS_MONT[i])),
            FIPS203_APPENDIX_A_GAMMAS[i].rem_euclid(qk),
            "ζ^(2·BitRev7({i})+1)"
        );
    }
    for k in 1..256 {
        assert_eq!(
            i64::from(dsa_plain(DSA_ZETAS_MONT[k])),
            FIPS204_APPENDIX_B_ZETAS[k],
            "zetas[{k}]"
        );
    }
    assert_eq!(i64::from(dsa_plain(DSA_ZETAS_MONT[0])), 1);
}

#[test]
fn the_scale_rows_equal_their_derivations() {
    let (qk, qd) = (u64::from(PQ_MLKEM_Q), u64::from(PQ_MLDSA_Q));
    assert_eq!(u64::from(PQ_MLKEM_NTT_SCALE) * 128 % qk, 1);
    assert_eq!(u64::from(PQ_MLDSA_NTT_SCALE) * 256 % qd, 1);
    assert_eq!(
        u64::from(PQ_MLKEM_NTT_SCALE_MONT) * 128 % qk,
        (1u64 << 16) % qk,
        "128⁻¹·2^16 ≡ 2^9 (mod q)"
    );
    assert_eq!(
        u64::from(PQ_MLDSA_NTT_SCALE_MONT) * 256 % qd,
        (1u64 << 32) % qd
    );
}

fn splitmix(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// The oracle: schoolbook multiplication in Z_q[X]/(X^256 + 1), canonical, with `%`.
fn negacyclic(a: &[u32; N], b: &[u32; N], q: u32) -> [u32; N] {
    let q = i128::from(q);
    let mut acc = [0i128; N];
    for i in 0..N {
        for j in 0..N {
            let p = i128::from(a[i]) * i128::from(b[j]);
            if i + j < N {
                acc[i + j] += p;
            } else {
                acc[i + j - N] -= p; // X^256 = −1
            }
        }
    }
    acc.map(|c| c.rem_euclid(q) as u32)
}

fn inputs(q: u32, seed: u64) -> Vec<[u32; N]> {
    let mut s = seed;
    let mut v: Vec<[u32; N]> = (0..48)
        .map(|_| {
            let mut c = [0u32; N];
            for x in &mut c {
                *x = (splitmix(&mut s) % u64::from(q)) as u32;
            }
            c
        })
        .collect();
    for i in [0, 1, 2, 127, 128, 255] {
        let mut c = [0u32; N];
        c[i] = 1;
        v.push(c);
    }
    v.push([q - 1; N]);
    v
}

#[test]
fn kem_ntt_multiplies_negacyclically_and_inverts() {
    let q = u32::from(PQ_MLKEM_Q);
    let v = inputs(q, 0x4D4C_4B45_4D20_3230);
    for (k, a) in v.iter().enumerate() {
        let pa = KemPoly::new(*a).expect("reduced");
        assert_eq!(pa.ntt().ntt_inverse().coefficients(), a, "round trip {k}");
        let b = &v[(k * 7 + 3) % v.len()];
        let pb = KemPoly::new(*b).expect("reduced");
        let product = pa.ntt().multiply_ntts(&pb.ntt()).ntt_inverse();
        assert_eq!(product.coefficients(), &negacyclic(a, b, q), "product {k}");
    }
}

#[test]
fn dsa_ntt_multiplies_negacyclically_and_inverts() {
    let q = PQ_MLDSA_Q;
    let v = inputs(q, 0x4D4C_4453_4120_3230);
    for (k, a) in v.iter().enumerate() {
        let pa = DsaPoly::new(*a).expect("reduced");
        assert_eq!(pa.ntt().ntt_inverse().coefficients(), a, "round trip {k}");
        let b = &v[(k * 7 + 3) % v.len()];
        let pb = DsaPoly::new(*b).expect("reduced");
        let product = pa.ntt().multiply_ntt(&pb.ntt()).ntt_inverse();
        assert_eq!(product.coefficients(), &negacyclic(a, b, q), "product {k}");
    }
}

#[test]
fn an_unreduced_coefficient_is_refused_by_index() {
    let mut c = [0u32; N];
    c[17] = u32::from(PQ_MLKEM_Q);
    assert_eq!(
        KemPoly::new(c),
        Err(PqArithRefusal::CoefficientNotReduced {
            index: 17,
            value: 3329,
            modulus: 3329
        })
    );
    let mut d = [0u32; N];
    d[255] = u32::MAX;
    assert_eq!(
        DsaPoly::new(d),
        Err(PqArithRefusal::CoefficientNotReduced {
            index: 255,
            value: u32::MAX,
            modulus: PQ_MLDSA_Q
        })
    );
}
