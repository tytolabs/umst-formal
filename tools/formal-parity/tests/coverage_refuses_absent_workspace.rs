// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0

//! Tests for `FORMAL-PARITY-COVERAGE-REFUSES-ABSENT-WORKSPACE`:
//! `formal-parity coverage` refuses with a typed `AbsentWorkspaceForConsumerRows`
//! finding whenever any covered parity row declares a `consumer` crate and
//! `--workspace` was omitted (and no ancestor workspace holds the repository),
//! resolves those consumers and exits 0 when `--workspace` is provided, and
//! allows pure proof modules with zero consumer-crate rows without `--workspace`.

use formal_parity::run;
use serde_json::{json, Value};
use std::path::{Path, PathBuf};
use std::process::Command;

fn write_file(path: &Path, text: &str) {
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent).expect("create parent dir");
    }
    std::fs::write(path, text).expect("write fixture file");
}

fn init_git(dir: &Path) {
    for args in [
        &["init", "-q"][..],
        &["config", "user.email", "test@example.invalid"],
        &["config", "user.name", "fixture"],
        &["add", "-A"],
        &["commit", "-q", "-m", "init"],
    ] {
        let status = Command::new("git")
            .current_dir(dir)
            .args(args)
            .status()
            .expect("run git");
        assert!(status.success(), "git {args:?} failed in {}", dir.display());
    }
}

fn make_standalone_formal_repo(tag: &str, consumer: Value) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "formal-parity-absent-ws-{tag}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create repo dir");

    write_file(
        &dir.join("umst.toml"),
        "path = \"umst/umst-formal-fixture\"\n",
    );
    write_file(
        &dir.join("lakefile.lean"),
        "import Lake\nopen Lake DSL\npackage Fixture\n@[default_target]\nlean_lib Fixture where\n  srcDir := \"Lean\"\n  roots := #[`Laws]\n",
    );
    write_file(
        &dir.join("Lean/Laws.lean"),
        "theorem law_a : True := trivial\n",
    );
    write_file(
        &dir.join("Coq/Laws.v"),
        "Theorem law_a : True. Proof. exact I. Qed.\n",
    );
    write_file(
        &dir.join("Agda/Laws.agda"),
        "module Laws where\nlaw-a : Set\nlaw-a = Set\n",
    );
    write_file(
        &dir.join("Haskell/Laws.hs"),
        "module Laws where\nlaw_a :: ()\nlaw_a = ()\n",
    );
    let doc = json!({
        "schema": "umst_formal_parity_v1",
        "contract_modules": [],
        "max_absent": 0,
        "statements": [
            {
                "id": "laws.a",
                "statement": "fixture law",
                "lean": {"name": "law_a", "file": "Lean/Laws.lean", "twin_kind": "Proved"},
                "coq": {"name": "law_a", "file": "Coq/Laws.v", "twin_kind": "Proved"},
                "agda": {"name": "law-a", "file": "Agda/Laws.agda", "twin_kind": "Proved"},
                "haskell": {"name": "law_a", "file": "Haskell/Laws.hs", "twin_kind": "Spec"},
                "consumer": consumer
            }
        ]
    });
    write_file(
        &dir.join("formal_parity.json"),
        &(serde_json::to_string_pretty(&doc).expect("render parity json") + "\n"),
    );
    write_file(
        &dir.join("lean_only_debt.json"),
        "{\"schema\": \"umst_lean_only_debt_v1\", \"entries\": [{\"file\": \"Lean/Laws.lean\", \"kind\": \"theorem\", \"name\": \"law_a\"}]}\n",
    );
    write_file(
        &dir.join("unwired_debt.json"),
        "{\"schema\": \"umst_unwired_debt_v1\", \"entries\": []}\n",
    );
    write_file(
        &dir.join("twin_debt.json"),
        "{\"schema\": \"umst_twin_debt_v1\", \"entries\": [{\"id\": \"laws.a\"}]}\n",
    );
    init_git(&dir);
    dir
}

fn make_workspace_with_consumer(tag: &str) -> PathBuf {
    let ws = std::env::temp_dir().join(format!(
        "formal-parity-ws-{tag}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&ws);
    std::fs::create_dir_all(&ws).expect("create workspace dir");
    write_file(
        &ws.join("umst/fixture-kernel/Cargo.toml"),
        "[package]\nname = \"fixture-kernel\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    write_file(
        &ws.join("umst/fixture-kernel/src/lib.rs"),
        "pub const LAW_A_BOUND: u64 = 1;\n",
    );
    init_git(&ws);
    ws
}

#[test]
fn coverage_without_workspace_refuses_consumer_rows_with_typed_fault() {
    let repo = make_standalone_formal_repo(
        "refuse",
        json!({"crate": "fixture-kernel", "item": "LAW_A_BOUND"}),
    );
    let json_path = repo.join("coverage_report.json");
    let args: Vec<String> = [
        "coverage",
        "--root",
        &repo.display().to_string(),
        "--json",
        &json_path.display().to_string(),
    ]
    .iter()
    .map(|s| (*s).to_string())
    .collect();

    let out = run(&args, Path::new("/"));
    assert_ne!(
        out.code, 0,
        "coverage without --workspace must refuse consumer rows; stdout={} stderr={}",
        out.stdout, out.stderr
    );
    assert!(
        out.stderr.contains("AbsentWorkspaceForConsumerRows"),
        "stderr must name AbsentWorkspaceForConsumerRows: {}",
        out.stderr
    );
    let report: Value = serde_json::from_str(
        &std::fs::read_to_string(&json_path).expect("read coverage_report.json"),
    )
    .expect("parse json");
    let has_typed = report["refusals"]
        .as_array()
        .expect("refusals array")
        .iter()
        .any(|r| r["kind"] == "AbsentWorkspaceForConsumerRows");
    assert!(has_typed, "JSON refusals must contain AbsentWorkspaceForConsumerRows: {report}");

    let _ = std::fs::remove_dir_all(&repo);
}

#[test]
fn coverage_with_workspace_resolves_consumers_and_exits_zero() {
    let repo = make_standalone_formal_repo(
        "resolved",
        json!({"crate": "fixture-kernel", "item": "LAW_A_BOUND"}),
    );
    let ws = make_workspace_with_consumer("resolved");
    let args: Vec<String> = [
        "coverage",
        "--root",
        &repo.display().to_string(),
        "--workspace",
        &ws.display().to_string(),
    ]
    .iter()
    .map(|s| (*s).to_string())
    .collect();

    let out = run(&args, Path::new("/"));
    assert_eq!(
        out.code, 0,
        "coverage with --workspace must resolve consumer and exit 0; stdout={} stderr={}",
        out.stdout, out.stderr
    );
    assert!(
        out.stdout.contains("consumers resolved against 1 workspace crates"),
        "expected resolved workspace crates in stdout: {}",
        out.stdout
    );
    assert!(
        out.stderr.is_empty(),
        "expected empty stderr when resolved: {}",
        out.stderr
    );

    let _ = std::fs::remove_dir_all(&repo);
    let _ = std::fs::remove_dir_all(&ws);
}

#[test]
fn pure_proof_module_without_consumer_rows_passes_without_workspace() {
    let repo = make_standalone_formal_repo(
        "pure",
        json!({"absent": {"cell": "PURE-PROOF-ONLY"}}),
    );
    let args: Vec<String> = ["coverage", "--root", &repo.display().to_string()]
        .iter()
        .map(|s| (*s).to_string())
        .collect();

    let out = run(&args, Path::new("/"));
    assert_eq!(
        out.code, 0,
        "pure proof module with zero consumer crates must pass without --workspace; stdout={} stderr={}",
        out.stdout, out.stderr
    );
    assert!(
        !out.stderr.contains("AbsentWorkspaceForConsumerRows"),
        "pure proof module must not emit AbsentWorkspaceForConsumerRows: {}",
        out.stderr
    );

    let _ = std::fs::remove_dir_all(&repo);
}
