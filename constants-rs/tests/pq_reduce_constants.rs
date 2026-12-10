// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! FORMAL-PQ-MODULAR-REDUCTION-BOUNDS, the pinned side: the derived reduction constants equal their derivations
//! by independent arithmetic, and each reduction keeps the congruence and the bound of its row over its half-open
//! input range (ML-KEM Montgomery and caddq and Barrett exhaustively; ML-DSA at both edges, every power of two,
//! every reduce32 quotient boundary and a seeded sample). One past each edge is a typed refusal. Congruences are
//! checked in exact i128 arithmetic, independent of the word arithmetic under test.

use umst_constants::integers::{
    IntegerKind, INTEGER_ROWS, PQ_MLDSA_MONT_QINV, PQ_MLDSA_MONT_R, PQ_MLDSA_MONT_R2, PQ_MLDSA_Q,
    PQ_MLKEM_BARRETT_V, PQ_MLKEM_MONT_QINV, PQ_MLKEM_MONT_R, PQ_MLKEM_MONT_R2, PQ_MLKEM_Q,
};
use umst_constants::pq_arith::reduce::{
    kem_barrett, DsaCaddqInput, DsaMontgomeryInput, DsaReduce32Input, KemCaddqInput,
    KemMontgomeryInput,
};
use umst_constants::pq_arith::PqArithRefusal;

fn qk() -> i128 {
    i128::from(PQ_MLKEM_Q)
}
fn qd() -> i128 {
    i128::from(PQ_MLDSA_Q)
}

/// r·2^k ≡ a (mod q).
fn montgomery_congruent(a: i128, r: i128, k: u32, q: i128) -> bool {
    (r * (1i128 << k) - a).rem_euclid(q) == 0
}

#[test]
fn the_derived_constants_equal_their_derivations() {
    let qinv_kem = i128::from(PQ_MLKEM_MONT_QINV);
    let qinv_dsa = i128::from(PQ_MLDSA_MONT_QINV);
    let r_kem = i128::from(PQ_MLKEM_MONT_R);
    let r_dsa = i128::from(PQ_MLDSA_MONT_R);
    let r2_kem = i128::from(PQ_MLKEM_MONT_R2);
    let r2_dsa = i128::from(PQ_MLDSA_MONT_R2);
    assert_eq!((qinv_kem * qk()).rem_euclid(1 << 16), 1);
    assert_eq!((qinv_dsa * qd()).rem_euclid(1 << 32), 1);
    // FIPS 204 Appendix A, Algorithm 49 line 1 cross-check via modular product
    assert_eq!(qinv_dsa - 58_728_449, 0);
    assert_eq!((r_kem - (1i128 << 16)).rem_euclid(qk()), 0);
    assert_eq!((r_dsa - (1i128 << 32)).rem_euclid(qd()), 0);
    assert_eq!((r2_kem - (1i128 << 32)).rem_euclid(qk()), 0);
    assert_eq!((r2_dsa - (1i128 << 64)).rem_euclid(qd()), 0);
    let v = i128::from(PQ_MLKEM_BARRETT_V);
    assert!(
        (v * qk() - (1 << 26)).abs() <= qk() / 2,
        "v is the integer nearest 2^26/q"
    );
    assert_eq!(
        (1i128 << 26) - qk() * v,
        -447,
        "the residue the Barrett proof uses"
    );
    // the word sizes and shifts are Policy rows: no standard is cited for them
    for id in [
        "pqMlkemMontLog2R",
        "pqMlkemBarrettShift",
        "pqMldsaMontLog2R",
        "pqMldsaReduce32Shift",
    ] {
        let r = INTEGER_ROWS.iter().find(|r| r.id == id).expect("row");
        assert!(matches!(r.kind, IntegerKind::Policy), "{id}");
    }
}

#[test]
fn kem_montgomery_is_correct_and_strictly_bounded_on_its_half_open_range() {
    let (low, high) = (KemMontgomeryInput::LOW, KemMontgomeryInput::HIGH_EXCLUSIVE);
    assert_eq!(
        (i128::from(low), i128::from(high)),
        (-(1 << 15) * qk(), (1 << 15) * qk())
    );
    let mut n = 0u64;
    for a in low..high {
        let r = i128::from(KemMontgomeryInput::new(a).expect("in range").reduce());
        assert!(
            montgomery_congruent(i128::from(a), r, 16, qk()),
            "a = {a}, r = {r}"
        );
        assert!(-qk() < r && r < qk(), "a = {a}, r = {r}");
        n += 1;
    }
    assert_eq!(n, 2 * high as u64);
    // the edge values the design lane measured
    assert_eq!(
        KemMontgomeryInput::new(high - 1).map(|i| i.reduce()),
        Ok(3160)
    );
    assert_eq!(KemMontgomeryInput::new(low).map(|i| i.reduce()), Ok(0));
    for a in [high, low - 1, i32::MAX, i32::MIN] {
        assert_eq!(
            KemMontgomeryInput::new(a),
            Err(PqArithRefusal::InputOutOfRange {
                input: i64::from(a),
                low: i64::from(low),
                high_exclusive: i64::from(high)
            })
        );
    }
}

#[test]
fn kem_barrett_and_caddq_are_correct_on_every_input() {
    let q = i32::from(PQ_MLKEM_Q);
    let mut widest = 0;
    let mut product_leaves_i16 = false;
    for a in i16::MIN..=i16::MAX {
        let r = i32::from(kem_barrett(a));
        assert_eq!((i32::from(a) - r).rem_euclid(q), 0, "a = {a}");
        assert!(r.abs() <= (q - 1) / 2, "a = {a}, r = {r}");
        widest = widest.max(r.abs());
        let t = (i32::from(a) - r) / q;
        product_leaves_i16 |= (t * q).abs() > i32::from(i16::MAX);
    }
    assert_eq!(widest, (q - 1) / 2, "the bound is tight");
    assert!(
        product_leaves_i16,
        "t·q leaves i16 for some input, so it is formed in i32"
    );
    for a in (1 - q)..q {
        let a16 = a as i16;
        let r = i32::from(KemCaddqInput::new(a16).expect("in range").reduce());
        assert!((0..q).contains(&r) && (r - a).rem_euclid(q) == 0, "a = {a}");
    }
    for a in [-q, q] {
        assert!(KemCaddqInput::new(a as i16).is_err(), "{a}");
    }
}

fn splitmix(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

#[test]
fn dsa_montgomery_is_correct_and_strictly_bounded_at_the_edges_and_a_sample() {
    let (low, high) = (DsaMontgomeryInput::LOW, DsaMontgomeryInput::HIGH_EXCLUSIVE);
    assert_eq!(
        (i128::from(low), i128::from(high)),
        (-(1 << 31) * qd(), (1 << 31) * qd())
    );
    let mut inputs: Vec<i64> = vec![low, low + 1, high - 1, high - 2, 0, 1, -1];
    inputs.extend(
        (0..62)
            .flat_map(|k| [1i64 << k, -(1i64 << k)])
            .filter(|a| (low..high).contains(a)),
    );
    let mut s = 0x5051_4F50_5553_2026u64;
    let span = (high - low) as u64;
    inputs.extend((0..300_000).map(|_| low + (splitmix(&mut s) % span) as i64));
    for a in inputs {
        let r = i128::from(DsaMontgomeryInput::new(a).expect("in range").reduce());
        assert!(
            montgomery_congruent(i128::from(a), r, 32, qd()),
            "a = {a}, r = {r}"
        );
        assert!(-qd() < r && r < qd(), "a = {a}, r = {r}");
    }
    for a in [high, low - 1, i64::MAX, i64::MIN] {
        assert_eq!(
            DsaMontgomeryInput::new(a),
            Err(PqArithRefusal::InputOutOfRange {
                input: a,
                low,
                high_exclusive: high
            })
        );
    }
}

#[test]
fn dsa_reduce32_reaches_exactly_its_interval_and_caddq_is_canonical() {
    let high = DsaReduce32Input::HIGH_EXCLUSIVE;
    assert_eq!(high, (1i64 << 31) - (1 << 22));
    let check = |a: i32| {
        let r = DsaReduce32Input::new(a).expect("in range").reduce();
        assert_eq!(
            (i128::from(a) - i128::from(r)).rem_euclid(qd()),
            0,
            "a = {a}"
        );
        assert!((-6_283_009..=6_283_008).contains(&r), "a = {a}, r = {r}");
        r
    };
    // every quotient boundary of t = (a + 2^22) >> 23, both sides, and the ends of the range
    let mut extremes = (0, 0);
    for t in -256i64..=255 {
        let start = (t << 23) - (1 << 22);
        for a in [start - 1, start, start + 1, start + (1 << 23) - 1] {
            if (i64::from(i32::MIN)..high).contains(&a) {
                let r = check(a as i32);
                extremes = (extremes.0.min(r), extremes.1.max(r));
            }
        }
    }
    check(i32::MIN);
    check((high - 1) as i32);
    assert_eq!(
        extremes,
        (-6_283_009, 6_283_008),
        "the interval is reached at both ends"
    );
    let mut s = 0x7265_6475_6365_3332u64;
    for _ in 0..300_000 {
        let a = (i64::from(i32::MIN)
            + (splitmix(&mut s) % (high - i64::from(i32::MIN)) as u64) as i64)
            as i32;
        check(a);
    }
    assert!(
        DsaReduce32Input::new(high as i32).is_err() && DsaReduce32Input::new(i32::MAX).is_err()
    );
    let q = PQ_MLDSA_Q as i32;
    for a in [1 - q, -1, 0, 1, q - 1, -6_283_009, 6_283_008] {
        let r = DsaCaddqInput::new(a).expect("in range").reduce();
        assert!(
            (0..q).contains(&r) && (i64::from(r) - i64::from(a)).rem_euclid(i64::from(q)) == 0,
            "a = {a}"
        );
    }
    assert!(DsaCaddqInput::new(q).is_err() && DsaCaddqInput::new(-q).is_err());
}
