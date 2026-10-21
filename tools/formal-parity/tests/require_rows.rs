// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! Proof for cell FORMAL-PARITY-REQUIRE-ROWS: `--require ID...` fails a check whose named rows are absent or lack an
//! entry in one of the four languages, which the preflight and the plain parity check do not do (they pass a
//! repository that lacks the rows a formal cell's proof names).

use formal_parity::require::{require_rows, RequireFault};
use formal_parity::run;
use serde_json::{json, Value};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

static SEQ: AtomicUsize = AtomicUsize::new(0);

fn fixture() -> PathBuf {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("formal-parity-require-{}-{n}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("fixture dir");
    std::fs::canonicalize(&dir).expect("canonical fixture dir")
}

fn put(root: &Path, rel: &str, text: &str) {
    let path = root.join(rel);
    std::fs::create_dir_all(path.parent().expect("parent")).expect("dirs");
    std::fs::write(path, text).expect("write");
}

fn entry(name: &str, file: &str) -> Value {
    json!({"name": name, "file": file})
}

/// A repository whose declarations exist in all four languages, with rows that are complete, lack the Agda entry,
/// mark the Haskell entry absent and carry a malformed Coq entry.
fn repository() -> (PathBuf, Value) {
    let root = fixture();
    put(&root, "Lean/A.lean", "theorem alpha : True := trivial\ntheorem beta : True := trivial\ntheorem gamma : True := trivial\ntheorem delta : True := trivial\n");
    put(
        &root,
        "Coq/A.v",
        "Theorem alpha : True.\nTheorem beta : True.\nTheorem gamma : True.\nTheorem delta : True.\n",
    );
    put(
        &root,
        "Agda/A.agda",
        "alpha : Set\nbeta : Set\ngamma : Set\ndelta : Set\n",
    );
    put(
        &root,
        "Haskell/A.hs",
        "alpha :: Int\nbeta :: Int\ngamma :: Int\ndelta :: Int\n",
    );
    let full = |id: &str, n: &str| {
        json!({"id": id, "lean": entry(n, "Lean/A.lean"), "coq": entry(n, "Coq/A.v"),
               "agda": entry(n, "Agda/A.agda"), "haskell": entry(n, "Haskell/A.hs")})
    };
    let doc = json!({
        "contract_modules": [],
        "max_absent": 1,
        "statements": [
            full("row.complete", "alpha"),
            {"id": "row.no_agda", "lean": entry("beta", "Lean/A.lean"), "coq": entry("beta", "Coq/A.v"),
             "haskell": entry("beta", "Haskell/A.hs")},
            {"id": "row.absent_haskell", "lean": entry("gamma", "Lean/A.lean"), "coq": entry("gamma", "Coq/A.v"),
             "agda": entry("gamma", "Agda/A.agda"), "haskell": {"absent": "no Haskell form"}},
            {"id": "row.bad_coq", "lean": entry("delta", "Lean/A.lean"), "coq": {"file": "Coq/A.v"},
             "agda": entry("delta", "Agda/A.agda"), "haskell": entry("delta", "Haskell/A.hs")}
        ]
    });
    put(
        &root,
        "formal_parity.json",
        &serde_json::to_string_pretty(&doc).expect("json"),
    );
    (root, doc)
}

fn strings(ids: &[&str]) -> Vec<String> {
    ids.iter().map(|s| (*s).to_string()).collect()
}

fn run_in(root: &Path, args: &[&str]) -> (i32, String, String) {
    let args: Vec<String> = args.iter().map(|s| (*s).to_string()).collect();
    let out = run(&args, root);
    (out.code, out.stdout, out.stderr)
}

#[test]
fn a_present_four_language_row_satisfies_the_requirement() {
    let (_, doc) = repository();
    assert_eq!(require_rows(&doc, &strings(&["row.complete"])), []);
    assert_eq!(require_rows(&doc, &[]), [], "no required row, no fault");
}

#[test]
fn an_absent_row_and_a_row_missing_its_agda_entry_fail() {
    let (_, doc) = repository();
    assert_eq!(
        require_rows(&doc, &strings(&["row.nowhere"])),
        [RequireFault::RowAbsent {
            id: "row.nowhere".into()
        }]
    );
    assert_eq!(
        require_rows(&doc, &strings(&["row.no_agda"])),
        [RequireFault::LanguageMissing {
            id: "row.no_agda".into(),
            lang: "agda"
        }]
    );
}

#[test]
fn an_absent_or_malformed_entry_is_not_an_entry() {
    let (_, doc) = repository();
    assert_eq!(
        require_rows(&doc, &strings(&["row.absent_haskell"])),
        [RequireFault::LanguageAbsent {
            id: "row.absent_haskell".into(),
            lang: "haskell"
        }]
    );
    let found = require_rows(&doc, &strings(&["row.bad_coq"]));
    assert!(
        matches!(found.as_slice(), [RequireFault::EntryMalformed { id, .. }] if id == "row.bad_coq"),
        "{found:?}"
    );
}

#[test]
fn the_faults_of_several_ids_are_the_concatenation_of_the_faults_of_each() {
    let (_, doc) = repository();
    let ids = ["row.nowhere", "row.complete", "row.no_agda", "row.absent_haskell"];
    let whole = require_rows(&doc, &strings(&ids));
    let parts: Vec<RequireFault> = ids.iter().flat_map(|id| require_rows(&doc, &strings(&[id]))).collect();
    assert_eq!(whole, parts);
    assert_eq!(whole.len(), 3);
}

#[test]
fn the_command_exits_non_zero_when_a_named_row_falls_short() {
    // rows the plain check passes: one complete, one whose Haskell entry is marked absent within the bound
    let (root, doc) = repository();
    let statements = doc["statements"].as_array().expect("statements");
    let passing = json!({"contract_modules": [], "max_absent": 1, "statements": [statements[0], statements[2]]});
    put(
        &root,
        "formal_parity.json",
        &serde_json::to_string(&passing).expect("json"),
    );
    let (code, out, _) = run_in(&root, &["formal_parity.json"]);
    assert_eq!(
        (code, out.starts_with("formal parity: 2 statements")),
        (0, true),
        "the plain check passes"
    );

    let (code, _, err) = run_in(&root, &["formal_parity.json", "--require", "row.complete"]);
    assert_eq!(code, 0, "{err}");
    let (code, _, err) = run_in(&root, &["formal_parity.json", "--require", "row.nowhere"]);
    assert_eq!(code, 1, "the plain check cannot see a row that is not there");
    assert!(
        err.contains("FAIL: required row row.nowhere is absent from formal_parity.json"),
        "{err}"
    );
    let (code, _, err) = run_in(
        &root,
        &["formal_parity.json", "--require", "row.complete", "row.absent_haskell"],
    );
    assert_eq!(code, 1);
    assert!(
        err.contains("FAIL: required row row.absent_haskell marks its haskell entry absent"),
        "{err}"
    );
    assert!(!err.contains("row.complete"), "a satisfied row is not reported: {err}");

    // the full document: the row without its Agda entry is refused by the requirement as well as by the plain check
    let (root, _) = repository();
    let (code, _, err) = run_in(&root, &["formal_parity.json", "--require", "row.no_agda"]);
    assert_eq!(code, 1);
    assert!(
        err.contains("FAIL: required row row.no_agda lacks its agda entry"),
        "{err}"
    );

    let (code, _, err) = run_in(&root, &["--require"]);
    assert_eq!(code, 2, "a requirement with no id is a usage refusal: {err}");
}

#[test]
fn the_committed_parity_file_satisfies_a_row_it_holds_and_refuses_one_it_lacks() {
    let ws = formal_parity::formal_root();
    let (code, _, err) = run_in(&ws, &["--require", "process.feedback"]);
    assert_eq!(code, 0, "{err}");
    let (code, _, err) = run_in(&ws, &["--require", "process.feedback", "no.such.row.anywhere"]);
    assert_eq!(code, 1);
    assert!(err.contains("required row no.such.row.anywhere is absent"), "{err}");
}
