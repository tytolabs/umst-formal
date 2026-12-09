// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! An absent consumer names an open cell: under `coverage --require-clean` with `--worklist` and `--cell-status`, a
//! row whose consumer is `{"absent": {"cell": C}}` is clean only when C is filed in the worklist and open; an unfiled
//! cell is `ConsumerCellAbsent`, a closed one `ConsumerRowListedUnwired`. A row with `removed_at`, `superseded_by` or
//! `superseded_at` is closed whatever its status file says, a null value included, and every `--cell-status` directory is searched (the ADK
//! and the GDK receipt directories), so a closed cell never reads as open. One flag without the other, an unreadable
//! worklist, a malformed status file and two conflicting ones are typed refusals; with neither flag every absent
//! consumer is refused, as before.

use formal_parity::absent_cell::{
    filed_cells, judge, read_worklist, AbsentCellRefusal, AbsentConsumerFault, ClosedStatus, FiledCells, RowClosure,
};
use formal_parity::run;
use std::path::{Path, PathBuf};
use std::process::Command;

const LAKEFILE: &str = r#"import Lake
open Lake DSL

package fixture where

@[default_target]
lean_lib Fix where
  roots := #[`Main]
  srcDir := "."
"#;

const MAIN: &str = "theorem twin_ok : True := trivial\n";
const COQ: &str = "Theorem twin_ok : True.\nProof. exact I. Qed.\n";
const AGDA: &str = "module Twins where\nopen import Agda.Builtin.Unit\n\ntwin-ok : ⊤\ntwin-ok = tt\n";
const HASKELL: &str =
    "{-# LANGUAGE TypeOperators #-}\nmodule Twins where\nimport Data.Type.Equality\n\ntwin_ok :: Int :~: Int\ntwin_ok = Refl\n";

/// The fixture files of this test: the worklist, a malformed worklist, the ADK status directory `cell_status` and the
/// GDK status directory `gdk/_cell_status`. They live in this file, which carries the repository's SPDX header, and are
/// written to a temporary directory at the first use: a committed JSON fixture cannot carry an identifier the
/// workspace's spdx-guard reads.
const FIXTURE_FILES: &[(&str, &str)] = &[
    ("cell_status/AGREE-CELL.json", r#"{"schema": "cell_status_v1", "cell_id": "AGREE-CELL", "status": "COMPLETE"}"#),
    ("cell_status/CLOSED-CELL.json", r#"{"schema": "cell_status_v1", "cell_id": "CLOSED-CELL", "status": "COMPLETE"}"#),
    ("cell_status/COMPLETE-PENDING-CELL.json", r#"{"schema": "cell_status_v1", "cell_id": "COMPLETE-PENDING-CELL", "status": "COMPLETE-PENDING"}"#),
    ("cell_status/COMPLETED-CELL.json", r#"{"schema": "cell_status_v1", "cell_id": "COMPLETED-CELL", "status": "COMPLETED"}"#),
    ("cell_status/MULTIWORD-CELL.json", r#"{"schema": "cell_status_v1", "cell_id": "MULTIWORD-CELL", "status": "COMPLETE verified by two models"}"#),
    ("cell_status/REMOVED-CELL.json", r#"{"schema": "cell_status_v1", "cell_id": "REMOVED-CELL", "status": "CLAIMED"}"#),
    ("cell_status/PENDING-CELL.json", r#"{"schema": "cell_status_v1", "cell_id": "PENDING-CELL", "status": "CLAIMED"}"#),
    ("cell_status/SUPERSEDED-AT-CELL.json", r#"{"schema": "cell_status_v1", "cell_id": "SUPERSEDED-AT-CELL", "status": "CLAIMED"}"#),
    ("cell_status/SUPERSEDED-STATUS-CELL.json", r#"{"schema": "cell_status_v1", "cell_id": "SUPERSEDED-STATUS-CELL", "status": "SUPERSEDED"}"#),
    ("cell_status/UNFILED-CELL.json", r#"{"schema": "cell_status_v1", "cell_id": "UNFILED-CELL", "status": "CLAIMED"}"#),
    ("gdk/_cell_status/AGREE-CELL.json", r#"{"schema": "cell_status_v1", "cell_id": "AGREE-CELL", "status": "COMPLETE"}"#),
    ("gdk/_cell_status/GDK-CLOSED-CELL.json", r#"{"schema": "cell_status_v1", "cell_id": "GDK-CLOSED-CELL", "status": "COMPLETE"}"#),
    ("worklist.json", r#"{
 "schema": "fixture_worklist",
 "items": [
  {"id": "W-FIXTURE", "cells": [
   {"id": "OPEN-CELL", "title": "filed, no status file"},
   {"id": "PENDING-CELL", "title": "filed, status CLAIMED"},
   {"id": "CLOSED-CELL", "title": "filed, status COMPLETE"},
   {"id": "GDK-CLOSED-CELL", "title": "filed, status COMPLETE only under gdk/_cell_status"},
   {"id": "GDK-OPEN-CELL", "title": "filed, no status file in any directory"},
   {"id": "SUPERSEDED-ROW-CELL", "title": "filed, row superseded_by, no status file", "superseded_by": ["OPEN-CELL"]},
   {"id": "SUPERSEDED-AT-CELL", "title": "filed, row superseded_at, status file CLAIMED", "superseded_at": "2026-12-08T00:00:00Z"},
   {"id": "AGREE-CELL", "title": "filed, status COMPLETE in both directories"},
   {"id": "COMPLETE-PENDING-CELL", "title": "filed, status COMPLETE-PENDING"},
   {"id": "SUPERSEDED-STATUS-CELL", "title": "filed, status SUPERSEDED"},
   {"id": "MULTIWORD-CELL", "title": "filed, status COMPLETE followed by more words"},
   {"id": "COMPLETED-CELL", "title": "filed, status COMPLETED, which umst-adk reads as open"},
   {"id": "NULL-SUPERSEDED-CELL", "title": "filed, row superseded_by null, no status file", "superseded_by": null},
   {"id": "REMOVED-CELL", "title": "filed, row removed_at, status file CLAIMED", "removed_at": "2026-12-08T00:00:00Z", "removed_ucrs_seq": 1},
   {"id": "NULL-REMOVED-CELL", "title": "filed, row removed_at null, no status file", "removed_at": null}
  ]},
  {"id": "W-FIXTURE-NO-CELLS"}
 ]
}"#),
    ("worklist_malformed.json", r#"{"schema": "fixture_worklist", "items": [{"id": "W-FIXTURE", "cells": {"id": "OPEN-CELL"}}]}"#),
];

/// The fixture directory of this test, written once per test process.
fn fixtures() -> PathBuf {
    static DIR: std::sync::OnceLock<PathBuf> = std::sync::OnceLock::new();
    DIR.get_or_init(|| {
        let dir = std::env::temp_dir().join(format!("absent-consumer-fixtures-{}", std::process::id()));
        assert!(!dir.exists(), "fixture {} already exists", dir.display());
        for (rel, text) in FIXTURE_FILES {
            write(&dir, rel, text);
        }
        dir
    })
    .clone()
}

fn parity(cell: &str) -> String {
    format!(
        r#"{{"schema": "umst_formal_parity_v1", "contract_modules": [], "max_absent": 0, "statements": [
  {{"id": "twin_ok", "statement": "True",
    "lean": {{"name": "Fix.twin_ok", "file": "Lean/Main.lean", "twin_kind": "Proved"}},
    "coq": {{"name": "twin_ok", "file": "Coq/Twins.v", "twin_kind": "Proved"}},
    "agda": {{"name": "Twins.twin-ok", "file": "Agda/Twins.agda", "twin_kind": "Proved"}},
    "haskell": {{"name": "twin_ok", "file": "Haskell/Twins.hs", "twin_kind": "Proved"}},
    "consumer": {{"absent": {{"cell": "{cell}"}}}}}}
]}}
"#
    )
}

fn write(root: &Path, rel: &str, text: &str) {
    let p = root.join(rel);
    std::fs::create_dir_all(p.parent().expect("a fixture path has a parent")).expect("fixture directory");
    std::fs::write(p, text).expect("fixture file");
}

fn git(root: &Path, args: &[&str]) {
    let ok = Command::new("git")
        .arg("-C")
        .arg(root)
        .args(["-c", "user.name=fixture", "-c", "user.email=fixture@localhost", "-c", "commit.gpgsign=false"])
        .args(args)
        .status()
        .expect("git runs")
        .success();
    assert!(ok, "git {args:?} failed in the fixture");
}

/// A fixture formal repository, committed once, whose one fully twinned row names `cell` as its absent consumer.
fn fixture(tag: &str, cell: &str) -> PathBuf {
    let root = std::env::temp_dir().join(format!("absent-consumer-{tag}-{}", std::process::id()));
    assert!(!root.exists(), "fixture {} already exists", root.display());
    write(&root, "Lean/lakefile.lean", LAKEFILE);
    write(&root, "Lean/Main.lean", MAIN);
    write(&root, "Coq/Twins.v", COQ);
    write(&root, "Agda/Twins.agda", AGDA);
    write(&root, "Haskell/Twins.hs", HASKELL);
    write(&root, "formal_parity.json", &parity(cell));
    write(&root, "umst.toml", "name = \"fixture/workspace\"\npath = \"umst/umst-formal\"\n");
    git(&root, &["init", "-q"]);
    git(&root, &["add", "-A"]);
    git(&root, &["commit", "-q", "-m", "fixture base"]);
    root
}

/// `coverage --require-clean Lean/Main.lean` over `root` with `extra` arguments: exit code, stdout, stderr.
fn coverage_of(root: &Path, extra: &[String]) -> (i32, String, String) {
    let mut args: Vec<String> = ["coverage", "--root", &root.to_string_lossy(), "--require-clean", "Lean/Main.lean"]
        .iter()
        .map(ToString::to_string)
        .collect();
    args.extend(extra.iter().cloned());
    let out = run(&args, Path::new("/"));
    (out.code, out.stdout, out.stderr)
}

/// `--worklist` and one `--cell-status` per fixture directory in `dirs`.
fn flags_with(worklist: &str, dirs: &[&str]) -> Vec<String> {
    let f = fixtures();
    let mut v = vec!["--worklist".to_string(), f.join(worklist).to_string_lossy().into_owned()];
    for d in dirs {
        v.push("--cell-status".into());
        v.push(f.join(d).to_string_lossy().into_owned());
    }
    v
}

fn both_flags(worklist: &str) -> Vec<String> {
    flags_with(worklist, &["cell_status"])
}

/// The ADK and the GDK fixture status directories.
fn both_dirs() -> Vec<String> {
    flags_with("worklist.json", &["cell_status", "gdk/_cell_status"])
}

/// The filed cells of the fixture worklist over the fixture directories `dirs`.
fn fixture_cells(dirs: &[&str]) -> Result<FiledCells, AbsentCellRefusal> {
    let worklist = read_worklist(&fixtures().join("worklist.json")).expect("the fixture worklist reads");
    filed_cells(&worklist, &dirs.iter().map(|d| fixtures().join(d)).collect::<Vec<_>>())
}

#[test]
fn a_filed_cell_with_no_status_file_is_accepted() {
    let root = fixture("open", "OPEN-CELL");
    let (code, stdout, stderr) = coverage_of(&root, &both_flags("worklist.json"));
    assert_eq!(code, 0, "{stdout}{stderr}");
    assert!(!stderr.contains("NotClean"), "{stderr}");
}

#[test]
fn a_filed_cell_with_an_open_status_is_accepted() {
    let root = fixture("pending", "PENDING-CELL");
    let (code, stdout, stderr) = coverage_of(&root, &both_flags("worklist.json"));
    assert_eq!(code, 0, "{stdout}{stderr}");
}

#[test]
fn a_filed_cell_that_closed_is_listed_unwired() {
    let root = fixture("closed", "CLOSED-CELL");
    let (code, _, stderr) = coverage_of(&root, &both_flags("worklist.json"));
    assert_eq!(code, 1, "{stderr}");
    assert!(
        stderr.contains(
            "NotClean: Lean/Main.lean: twin_ok: ConsumerRowListedUnwired: row twin_ok names the absent consumer cell CLOSED-CELL, which closed COMPLETE"
        ),
        "{stderr}"
    );
}

#[test]
fn an_unfiled_cell_is_absent_even_with_a_status_file() {
    let root = fixture("unfiled", "UNFILED-CELL");
    let (code, _, stderr) = coverage_of(&root, &both_flags("worklist.json"));
    assert_eq!(code, 1, "{stderr}");
    assert!(
        stderr.contains("NotClean: Lean/Main.lean: twin_ok: ConsumerCellAbsent: row twin_ok names the absent consumer cell UNFILED-CELL"),
        "{stderr}"
    );
}

#[test]
fn one_flag_without_the_other_is_a_typed_refusal() {
    let root = fixture("one-flag", "OPEN-CELL");
    let flags = both_flags("worklist.json");
    let (code, _, stderr) = coverage_of(&root, &flags[..2]);
    assert_eq!(code, 2, "{stderr}");
    assert!(stderr.contains("FlagsUnpaired: --worklist is named without --cell-status"), "{stderr}");
    let (code, _, stderr) = coverage_of(&root, &flags[2..]);
    assert_eq!(code, 2, "{stderr}");
    assert!(stderr.contains("FlagsUnpaired: --cell-status is named without --worklist"), "{stderr}");
}

#[test]
fn a_malformed_or_unreadable_worklist_is_a_typed_refusal() {
    let root = fixture("malformed", "OPEN-CELL");
    let (code, _, stderr) = coverage_of(&root, &both_flags("worklist_malformed.json"));
    assert_eq!(code, 2, "{stderr}");
    assert!(stderr.contains("WorklistMalformed: items[0].cells is not an array"), "{stderr}");
    let (code, _, stderr) = coverage_of(&root, &both_flags("no_such_worklist.json"));
    assert_eq!(code, 2, "{stderr}");
    assert!(stderr.contains("WorklistUnreadable:"), "{stderr}");
}

#[test]
fn a_malformed_status_file_is_a_typed_refusal() {
    let dir = std::env::temp_dir().join(format!("absent-consumer-status-{}", std::process::id()));
    assert!(!dir.exists(), "fixture {} already exists", dir.display());
    write(&dir, "OPEN-CELL.json", "{\"status\": 7}");
    let worklist = read_worklist(&fixtures().join("worklist.json")).expect("the fixture worklist reads");
    assert!(matches!(
        filed_cells(&worklist, std::slice::from_ref(&dir)),
        Err(AbsentCellRefusal::CellStatusMalformed { cell, .. }) if cell == "OPEN-CELL"
    ));
    write(&dir, "OPEN-CELL.json", "not json");
    assert!(matches!(
        filed_cells(&worklist, std::slice::from_ref(&dir)),
        Err(AbsentCellRefusal::CellStatusMalformed { .. })
    ));
    assert!(matches!(
        filed_cells(&worklist, &[dir.clone(), dir.join("missing")]),
        Err(AbsentCellRefusal::CellStatusDirUnreadable { .. })
    ));
}

#[test]
fn with_no_flags_every_absent_consumer_is_refused_as_before() {
    let root = fixture("no-flags", "OPEN-CELL");
    let (code, _, stderr) = coverage_of(&root, &[]);
    assert_eq!(code, 1, "{stderr}");
    assert!(stderr.contains("row twin_ok names no consumer item"), "{stderr}");
}

#[test]
fn the_judge_splits_filed_cells_into_open_and_closed() {
    let filed = fixture_cells(&["cell_status"]).expect("the fixture status files read");
    assert_eq!(
        filed.open.iter().map(String::as_str).collect::<Vec<_>>(),
        ["COMPLETED-CELL", "GDK-CLOSED-CELL", "GDK-OPEN-CELL", "OPEN-CELL", "PENDING-CELL"],
        "with the ADK directory alone the GDK receipt is not read"
    );
    assert_eq!(filed.closed.get("CLOSED-CELL").map(String::as_str), Some("COMPLETE"));
    assert_eq!(judge("r", "OPEN-CELL", &filed), Ok(()));
    assert_eq!(judge("r", "PENDING-CELL", &filed), Ok(()));
    assert_eq!(
        judge("r", "CLOSED-CELL", &filed),
        Err(AbsentConsumerFault::ConsumerRowListedUnwired {
            row: "r".into(),
            cell: "CLOSED-CELL".into(),
            status: "COMPLETE".into()
        })
    );
    assert_eq!(
        judge("r", "UNFILED-CELL", &filed),
        Err(AbsentConsumerFault::ConsumerCellAbsent { row: "r".into(), cell: "UNFILED-CELL".into() })
    );
}

#[test]
fn a_gdk_cell_closed_only_under_the_gdk_directory_is_listed_unwired() {
    let root = fixture("gdk-closed", "GDK-CLOSED-CELL");
    let (code, _, stderr) = coverage_of(&root, &both_dirs());
    assert_eq!(code, 1, "{stderr}");
    assert!(
        stderr.contains(
            "NotClean: Lean/Main.lean: twin_ok: ConsumerRowListedUnwired: row twin_ok names the absent consumer cell GDK-CLOSED-CELL, which closed COMPLETE"
        ),
        "{stderr}"
    );
}

#[test]
fn a_superseded_row_is_listed_unwired_with_no_status_file() {
    let root = fixture("superseded-row", "SUPERSEDED-ROW-CELL");
    let (code, _, stderr) = coverage_of(&root, &both_dirs());
    assert_eq!(code, 1, "{stderr}");
    assert!(
        stderr.contains(
            "ConsumerRowListedUnwired: row twin_ok names the absent consumer cell SUPERSEDED-ROW-CELL, which closed SUPERSEDED"
        ),
        "{stderr}"
    );
}

#[test]
fn a_gdk_cell_with_no_file_anywhere_is_accepted() {
    let root = fixture("gdk-open", "GDK-OPEN-CELL");
    let (code, stdout, stderr) = coverage_of(&root, &both_dirs());
    assert_eq!(code, 0, "{stdout}{stderr}");
}

#[test]
fn the_worklist_row_decides_before_the_status_files_and_every_directory_is_searched() {
    let filed = fixture_cells(&["cell_status", "gdk/_cell_status"]).expect("the fixture status files read");
    assert_eq!(
        filed.open.iter().map(String::as_str).collect::<Vec<_>>(),
        ["COMPLETED-CELL", "GDK-OPEN-CELL", "OPEN-CELL", "PENDING-CELL"]
    );
    for (cell, status) in [
        ("GDK-CLOSED-CELL", "COMPLETE"),
        ("SUPERSEDED-ROW-CELL", "SUPERSEDED"),
        ("SUPERSEDED-AT-CELL", "SUPERSEDED"),
        ("AGREE-CELL", "COMPLETE"),
        ("CLOSED-CELL", "COMPLETE"),
        ("COMPLETE-PENDING-CELL", "COMPLETE-PENDING"),
        ("SUPERSEDED-STATUS-CELL", "SUPERSEDED"),
        ("MULTIWORD-CELL", "COMPLETE verified by two models"),
        ("NULL-SUPERSEDED-CELL", "SUPERSEDED"),
        ("REMOVED-CELL", "REMOVED"),
        ("NULL-REMOVED-CELL", "REMOVED"),
    ] {
        assert_eq!(filed.closed.get(cell).map(String::as_str), Some(status), "{cell}");
    }
}

#[test]
fn two_directories_that_disagree_on_a_cell_are_a_typed_refusal() {
    let base = std::env::temp_dir().join(format!("absent-consumer-conflict-{}", std::process::id()));
    assert!(!base.exists(), "fixture {} already exists", base.display());
    write(&base, "adk/PENDING-CELL.json", "{\"status\": \"CLAIMED\"}");
    write(&base, "gdk/PENDING-CELL.json", "{\"status\": \"COMPLETE\"}");
    let worklist = read_worklist(&fixtures().join("worklist.json")).expect("the fixture worklist reads");
    assert!(matches!(
        filed_cells(&worklist, &[base.join("adk"), base.join("gdk")]),
        Err(AbsentCellRefusal::CellStatusConflict { cell, readings }) if cell == "PENDING-CELL" && readings.len() == 2
    ));
}

/// `coverage` over a fixture whose row names `cell`, with both fixture directories: refused as listed unwired, the
/// detail naming the status the cell closed with.
fn assert_listed_unwired(tag: &str, cell: &str, status: &str) {
    let root = fixture(tag, cell);
    let (code, _, stderr) = coverage_of(&root, &both_dirs());
    assert_eq!(code, 1, "{stderr}");
    let want = format!(
        "NotClean: Lean/Main.lean: twin_ok: ConsumerRowListedUnwired: row twin_ok names the absent consumer cell {cell}, which closed {status} without wiring it"
    );
    assert!(stderr.contains(&want), "{stderr}");
}

#[test]
fn a_complete_pending_status_closes_the_cell() {
    assert_listed_unwired("complete-pending", "COMPLETE-PENDING-CELL", "COMPLETE-PENDING");
}

#[test]
fn a_superseded_status_closes_the_cell() {
    assert_listed_unwired("superseded-status", "SUPERSEDED-STATUS-CELL", "SUPERSEDED");
}

#[test]
fn a_multi_word_status_closes_by_its_first_word() {
    assert_listed_unwired("multiword", "MULTIWORD-CELL", "COMPLETE verified by two models");
}

/// The key's presence supersedes a row, a null value included (umst-adk `worklist_apply.rs` `is_superseded`).
#[test]
fn a_null_superseded_by_supersedes_the_row() {
    assert_listed_unwired("null-superseded", "NULL-SUPERSEDED-CELL", "SUPERSEDED");
}

/// `COMPLETED` is not a closing word: umst-adk `overlap_alert.rs` `closes` reads it as open, and so does this check.
#[test]
fn a_completed_status_reads_open_as_umst_adk_reads_it() {
    let root = fixture("completed", "COMPLETED-CELL");
    let (code, stdout, stderr) = coverage_of(&root, &both_dirs());
    assert_eq!(code, 0, "{stdout}{stderr}");
}

#[test]
fn the_closed_status_parse_is_the_first_word_against_exactly_three_words() {
    for (status, want) in [
        ("COMPLETE", Some(ClosedStatus::Complete)),
        ("COMPLETE-PENDING", Some(ClosedStatus::CompletePending)),
        ("SUPERSEDED", Some(ClosedStatus::Superseded)),
        ("COMPLETE verified by two models", Some(ClosedStatus::Complete)),
        ("  SUPERSEDED by X", Some(ClosedStatus::Superseded)),
        ("COMPLETED", None),
        ("complete", None),
        ("CLAIMED", None),
        ("FAILED-HONEST", None),
        ("", None),
    ] {
        assert_eq!(ClosedStatus::parse(status), want, "{status:?}");
    }
    let words: Vec<&str> = ClosedStatus::ALL.iter().map(|c| c.as_str()).collect();
    assert_eq!(words, ["COMPLETE", "COMPLETE-PENDING", "SUPERSEDED"]);
}

/// A removed row is closed whatever its status file says: umst-adk `worklist_snapshot.rs` `is_live` reads a row carrying
/// `removed_at` as not live, and the fixture's status file for the cell reads `CLAIMED`.
#[test]
fn a_removed_row_is_listed_unwired_whatever_its_status_file() {
    assert_listed_unwired("removed", "REMOVED-CELL", "REMOVED");
}

/// The key's presence removes a row, a null value included (`is_live` uses `contains_key`).
#[test]
fn a_null_removed_at_removes_the_row() {
    assert_listed_unwired("null-removed", "NULL-REMOVED-CELL", "REMOVED");
}

#[test]
fn the_row_closure_is_the_presence_of_a_key_umst_adk_reads_as_not_live() {
    for (row, want) in [
        (r#"{"id": "C"}"#, None),
        (r#"{"id": "C", "removed_ucrs_seq": 1}"#, None),
        (r#"{"id": "C", "removed_at": "2026-12-08T00:00:00Z"}"#, Some(RowClosure::Removed)),
        (r#"{"id": "C", "removed_at": null}"#, Some(RowClosure::Removed)),
        (r#"{"id": "C", "superseded_by": null}"#, Some(RowClosure::Superseded)),
        (r#"{"id": "C", "superseded_at": "2026-12-08T00:00:00Z"}"#, Some(RowClosure::Superseded)),
        (r#"{"id": "C", "superseded_by": ["D"], "removed_at": null}"#, Some(RowClosure::Removed)),
    ] {
        let row: serde_json::Value = serde_json::from_str(row).expect("the row is JSON");
        assert_eq!(RowClosure::of(&row), want, "{row}");
    }
    let words: Vec<&str> = RowClosure::ALL.iter().map(|c| c.as_str()).collect();
    assert_eq!(words, ["REMOVED", "SUPERSEDED"]);
}
