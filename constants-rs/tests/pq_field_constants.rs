// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! FORMAL-PQ-PRIME-FIELDS-AND-ROOTS, the pinned side: the generated moduli and roots carry the certificate and the
//! orders the theorems state, checked by arithmetic independent of the generator, and each row's proof link names
//! the theorems and the cell. A pinned value that departs from the proved one fails here.

use umst_constants::integers::{
    IntegerKind, Word, INTEGER_ROWS, PQ_MLDSA_N, PQ_MLDSA_Q, PQ_MLDSA_ZETA, PQ_MLKEM_N, PQ_MLKEM_Q,
    PQ_MLKEM_ZETA,
};
use umst_constants::pq_arith::field::{
    bitrev7, bitrev8, isqrt, pow_mod, td_bound_covers, td_check, MLDSA_TD_BOUND, MLKEM_TD_BOUND,
};
use umst_constants::Evidence;

#[test]
fn the_moduli_carry_the_trial_division_certificate_of_the_proofs() {
    let qk = u64::from(PQ_MLKEM_Q);
    let qd = u64::from(PQ_MLDSA_Q);
    assert_eq!((isqrt(qk), isqrt(qd)), (57, 2894));
    for (q, b) in [(qk, MLKEM_TD_BOUND), (qd, MLDSA_TD_BOUND)] {
        assert!(b * b <= q && q < (b + 1) * (b + 1), "b = ⌊√q⌋ for q = {q}");
        assert!(td_bound_covers(q, b) && td_check(q, b), "q = {q}");
        // the certificate refuses a composite and a bound too small to cover it
        assert!(!td_check(q - 1, b), "q − 1 = {} is even", q - 1);
    }
    let too_small = MLKEM_TD_BOUND - 1;
    assert!(
        !td_bound_covers(qk, too_small),
        "56² < 3329 < 57², so b = 56 does not cover"
    );
    assert_eq!(qk - 1, (1 << 8) * 13, "FIPS 203 §2.3");
    assert_eq!(qd - 1, (1 << 23) - (1 << 13), "FIPS 204 §2.3");
    let max_u64 = u64::MAX;
    assert_eq!(isqrt(max_u64), u64::from(u32::MAX));
}

/// The multiplicative order of z modulo prime q, over the divisors of q − 1 in increasing order.
fn order(z: u64, q: u64) -> u64 {
    (1..q)
        .find(|d| (q - 1).is_multiple_of(*d) && pow_mod(z, *d, q) == 1)
        .expect("z is a unit")
}

#[test]
fn the_roots_have_exactly_the_orders_the_transforms_need() {
    assert_eq!(
        order(u64::from(PQ_MLKEM_ZETA), u64::from(PQ_MLKEM_Q)),
        u64::from(PQ_MLKEM_N)
    );
    assert_eq!(
        order(u64::from(PQ_MLDSA_ZETA), u64::from(PQ_MLDSA_Q)),
        2 * u64::from(PQ_MLDSA_N)
    );
    // the design's planted fault: ζ = 16 is not a primitive 256-th root modulo 3329
    assert_ne!(order(16, u64::from(PQ_MLKEM_Q)), 256);
}

#[test]
fn the_bit_reversals_are_the_standards() {
    assert_eq!((bitrev7(1), bitrev7(64), bitrev7(127)), (64, 1, 127));
    assert_eq!((bitrev8(1), bitrev8(128), bitrev8(3)), (128, 1, 192));
    assert!((0..128u8).all(|i| bitrev7(bitrev7(i)) == i));
}

#[test]
fn each_field_row_names_its_theorems_and_cell() {
    let field: Vec<_> = INTEGER_ROWS
        .iter()
        .filter(|r| {
            [
                "pqMlkemQ",
                "pqMlkemZeta",
                "pqMldsaQ",
                "pqMldsaZeta",
                "pqMlkemN",
                "pqMldsaN",
            ]
            .contains(&r.id)
        })
        .collect();
    assert_eq!(field.len(), 6);
    for r in field {
        let (lo, hi): (i128, i128) = match r.word {
            Word::U16 => (0, u16::MAX.into()),
            Word::U32 => (0, u32::MAX.into()),
            w => panic!("{}: a field row is unsigned, not {w:?}", r.id),
        };
        assert!(lo <= r.value && r.value <= hi, "{}", r.id);
        match (r.id, r.proof) {
            ("pqMlkemN" | "pqMldsaN", None) => {
                assert!(matches!(r.kind, IntegerKind::Definition { .. }), "{}", r.id)
            }
            (_, Some(Evidence::Absent { follow_up })) => {
                assert_eq!(
                    follow_up.as_str(),
                    "FORMAL-PQ-PRIME-FIELDS-AND-ROOTS",
                    "{}",
                    r.id
                )
            }
            (_, Some(Evidence::Derived { row })) => {
                assert!(r.theorems.contains(&row.as_str()), "{}", r.id)
            }
            (id, other) => panic!("{id}: {other:?}"),
        }
        if r.id.ends_with('Q') {
            assert!(r.theorems.contains(&"pq.td_check_sound"), "{}", r.id);
        }
    }
}
