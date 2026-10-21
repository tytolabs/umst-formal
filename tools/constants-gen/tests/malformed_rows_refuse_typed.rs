// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! Malformed rows refuse typed: a missing or malformed input of the constants generator is a typed refusal that names
//! it, never a default. The inputs here are a lakefile that names no package, a bounds table without
//! `formal_parity.json`, and a parity document without its `statements`.

use constants_gen::{generate, Inputs, Parity, Refusal, Repo};
use std::path::{Path, PathBuf};

fn root() -> PathBuf {
    match std::env::var("UMST_FORMAL_ROOT") {
        Ok(r) => PathBuf::from(r),
        Err(_) => Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."),
    }
}

fn read(rel: &str) -> String {
    std::fs::read_to_string(root().join(rel)).unwrap_or_else(|e| panic!("{rel} is committed: {e}"))
}

fn run(parity: Option<&str>, lakefile: &str) -> Result<usize, Vec<Refusal>> {
    let constants = read("constants/constants.json");
    generate(&Inputs {
        constants_json: &constants,
        parity_json: parity,
        lakefile,
        readme: None,
    })
    .map(|g| g.files.len())
}

#[test]
fn a_lakefile_that_names_no_package_is_refused_and_the_directory_names_nothing() {
    for lakefile in [
        "",
        "import Lake\nlean_lib Foo\n",
        "package\n",
        "packages foo\n",
        "package «» where\n",
    ] {
        let err = run(Some(&read("formal_parity.json")), lakefile).expect_err(lakefile);
        assert!(
            err.contains(&Refusal::MissingField {
                owner: "Lean/lakefile.lean".into(),
                field: "package".into()
            }),
            "{lakefile:?}: {err:?}"
        );
        assert!(Repo::from_lakefile(lakefile).is_err());
    }
}

#[test]
fn a_bounds_table_without_the_parity_manifest_is_refused_not_read_as_no_rows() {
    let lakefile = read("Lean/lakefile.lean");
    let err = run(None, &lakefile).expect_err("the committed table holds bounds");
    assert!(
        err.contains(&Refusal::MissingField {
            owner: "inputs".into(),
            field: "formal_parity.json".into()
        }),
        "{err:?}"
    );
    assert!(
        run(Some(&read("formal_parity.json")), &lakefile).expect("the committed inputs generate")
            > 4
    );
}

#[test]
fn a_parity_document_without_its_statements_is_refused_not_read_as_empty() {
    let lakefile = read("Lean/lakefile.lean");
    for (doc, expected) in [
        (
            "{}",
            Refusal::MissingField {
                owner: "formal_parity.json".into(),
                field: "statements".into(),
            },
        ),
        (
            "{\"statements\": 3}",
            Refusal::WrongType {
                owner: "formal_parity.json".into(),
                field: "statements".into(),
                expected: "an array",
            },
        ),
    ] {
        let err = run(Some(doc), &lakefile).expect_err(doc);
        assert!(err.contains(&expected), "{doc}: {err:?}");
        assert_eq!(Parity::parse(doc).expect_err(doc), expected);
    }
    assert!(matches!(
        Parity::parse("not json"),
        Err(Refusal::NotJson { .. })
    ));
    assert!(Parity::parse("{\"statements\": []}")
        .expect("an empty list is stated")
        .0
        .is_empty());
}
