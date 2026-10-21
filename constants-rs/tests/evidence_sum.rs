// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! The evidence sum of the charter's six forms with the Definition split: each constructor is built through its
//! checks, an empty row id or follow-up cell is a typed refusal, and the name of a form is the name of its constructor.
//! The doctests of `src/evidence.rs` hold the compile-fail cases: a derived form without its row, and a row id built
//! around its check.

use umst_constants::evidence::{
    BoundedValue, Evidence, EvidenceRefusal, FollowUp, ParityRowId, StampDigest,
};

fn digest(byte: u8) -> StampDigest {
    StampDigest::new([byte; 32])
}

fn every_form() -> Result<[Evidence; 7], EvidenceRefusal> {
    Ok([
        Evidence::Derived {
            row: ParityRowId::new("process.feedback")?,
        },
        Evidence::Bounded {
            row: ParityRowId::new("constants.bound")?,
            value: BoundedValue::Cited,
        },
        Evidence::Measured {
            stamp_digest: digest(7),
        },
        Evidence::Cited,
        Evidence::Policy,
        Evidence::Definition,
        Evidence::Absent {
            follow_up: FollowUp::new("CONSTANTS-EVIDENCE-SUM-GENERATED")?,
        },
    ])
}

#[test]
fn a_form_is_named_by_its_constructor_in_the_order_the_sum_declares() {
    let forms = every_form().expect("the checks admit these ids");
    let charter = [
        "Derived",
        "Bounded",
        "Measured",
        "Cited",
        "Policy",
        "Definition",
        "Absent",
    ];
    for (form, name) in forms.iter().zip(charter) {
        let debug = format!("{form:?}");
        assert!(debug.starts_with(name), "{debug} is the {name} form");
    }
    for (i, form) in forms.iter().enumerate() {
        for other in &forms[i + 1..] {
            assert_ne!(form, other, "the seven forms are distinct values");
        }
    }
}

#[test]
fn an_empty_row_id_or_follow_up_cell_is_refused_and_a_name_is_kept() {
    let row_cases: [(&'static str, Result<&str, EvidenceRefusal>); 2] = [
        ("", Err(EvidenceRefusal::EmptyParityRowId)),
        ("process.feedback", Ok("process.feedback")),
    ];
    for (id, expected) in row_cases {
        assert_eq!(
            ParityRowId::new(id).map(|r| r.as_str()),
            expected,
            "row id {id:?}"
        );
    }
    let cell_cases: [(&'static str, Result<&str, EvidenceRefusal>); 2] = [
        ("", Err(EvidenceRefusal::EmptyFollowUp)),
        ("SOME-CELL", Ok("SOME-CELL")),
    ];
    for (cell, expected) in cell_cases {
        assert_eq!(
            FollowUp::new(cell).map(|f| f.as_str()),
            expected,
            "follow-up {cell:?}"
        );
    }
}

#[test]
fn a_bound_takes_a_cited_or_a_measured_value_and_the_two_differ() {
    let row = ParityRowId::new("constants.bound").expect("non-empty");
    let cited = Evidence::Bounded {
        row,
        value: BoundedValue::Cited,
    };
    let measured = Evidence::Bounded {
        row,
        value: BoundedValue::Measured {
            stamp_digest: digest(1),
        },
    };
    assert_ne!(cited, measured);
    assert_ne!(
        measured,
        Evidence::Bounded {
            row,
            value: BoundedValue::Measured {
                stamp_digest: digest(2)
            }
        }
    );
    assert_ne!(digest(3), digest(4));
}
