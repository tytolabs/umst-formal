// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0

//! Tests for `FORMAL-PARITY-COVERAGE-DEFAULT-BASE-AND-SYMLINK-CRATES`:
//! 1. Committing a planted extra entry in `unwired_debt.json`, `twin_debt.json`,
//!    or `lean_only_debt.json` and running `coverage` without `--diff` exits
//!    non-zero naming `UnwiredDebtGrew`, `TwinDebtGrew`, and `DebtGrew`.
//! 2. Committing a debt shrink without `--diff` exits 0, single-commit root
//!    fixtures stay green, and a single-commit shallow repo with a non-empty
//!    debt file whose `generated_from` differs from `HEAD` refuses
//!    `AbsentBaseForDebtCheck`.
//! 3. A workspace whose `umst/<repo>` children are symlinks (even with a
//!    symlink loop present) resolves every consumer crate identically to real
//!    directories.

use formal_parity::run;
use serde_json::{json, Value};
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::process::Command;

fn write_file(path: &Path, text: &str) {
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent).expect("create parent dir");
    }
    std::fs::write(path, text).expect("write fixture file");
}

fn git(dir: &Path, args: &[&str]) {
    let status = Command::new("git")
        .current_dir(dir)
        .args(args)
        .status()
        .expect("run git");
    assert!(status.success(), "git {args:?} failed in {}", dir.display());
}

fn make_base_repo(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "formal-parity-default-base-{tag}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create repo dir");

    write_file(&dir.join("umst.toml"), "path = \"umst/umst-formal-base-fixture\"\n");
    write_file(
        &dir.join("lakefile.lean"),
        "import Lake\nopen Lake DSL\npackage Fixture\n@[default_target]\nlean_lib Fixture where\n  srcDir := \"Lean\"\n  roots := #[`Laws]\n",
    );
    write_file(
        &dir.join("Lean/Laws.lean"),
        "theorem law_a : True := trivial\ntheorem law_b : True := trivial\n",
    );
    write_file(
        &dir.join("Coq/Laws.v"),
        "Theorem law_a : True. Proof. exact I. Qed.\nTheorem law_b : True. Proof. exact I. Qed.\n",
    );
    write_file(
        &dir.join("Agda/Laws.agda"),
        "module Laws where\nlaw-a : Set\nlaw-a = Set\nlaw-b : Set\nlaw-b = Set\n",
    );
    write_file(
        &dir.join("Haskell/Laws.hs"),
        "module Laws where\nlaw_a :: ()\nlaw_a = ()\nlaw_b :: ()\nlaw_b = ()\n",
    );
    let doc = json!({
        "schema": "umst_formal_parity_v1",
        "contract_modules": [],
        "max_absent": 0,
        "statements": [
            {
                "id": "laws.a",
                "statement": "law a",
                "lean": {"name": "law_a", "file": "Lean/Laws.lean", "twin_kind": "Proved"},
                "coq": {"name": "law_a", "file": "Coq/Laws.v", "twin_kind": "Proved"},
                "agda": {"name": "law-a", "file": "Agda/Laws.agda", "twin_kind": "Proved"},
                "haskell": {"name": "law_a", "file": "Haskell/Laws.hs", "twin_kind": "Spec"},
                "consumer": {"absent": {"cell": "FIXTURE-CELL"}}
            },
            {
                "id": "laws.b",
                "statement": "law b",
                "lean": {"name": "law_b", "file": "Lean/Laws.lean", "twin_kind": "Proved"},
                "coq": {"name": "law_b", "file": "Coq/Laws.v", "twin_kind": "Proved"},
                "agda": {"name": "law-b", "file": "Agda/Laws.agda", "twin_kind": "Proved"},
                "haskell": {"name": "law_b", "file": "Haskell/Laws.hs", "twin_kind": "Spec"},
                "consumer": {"absent": {"cell": "FIXTURE-CELL"}}
            }
        ]
    });
    write_file(
        &dir.join("formal_parity.json"),
        &(serde_json::to_string_pretty(&doc).expect("render parity") + "\n"),
    );
    write_file(
        &dir.join("lean_only_debt.json"),
        "{\"schema\": \"umst_lean_only_debt_v1\", \"entries\": [{\"file\": \"Lean/Laws.lean\", \"kind\": \"theorem\", \"name\": \"law_a\"}, {\"file\": \"Lean/Laws.lean\", \"kind\": \"theorem\", \"name\": \"law_b\"}]}\n",
    );
    write_file(
        &dir.join("unwired_debt.json"),
        "{\"schema\": \"umst_unwired_debt_v1\", \"entries\": []}\n",
    );
    write_file(
        &dir.join("twin_debt.json"),
        "{\"schema\": \"umst_twin_debt_v1\", \"entries\": [{\"id\": \"laws.a\"}, {\"id\": \"laws.b\"}]}\n",
    );
    git(&dir, &["init", "-q"]);
    git(&dir, &["config", "user.email", "test@example.invalid"]);
    git(&dir, &["config", "user.name", "fixture"]);
    git(&dir, &["add", "-A"]);
    git(&dir, &["commit", "-q", "-m", "base"]);
    dir
}

#[test]
fn committed_debt_growth_is_refused_without_diff_flag() {
    let repo = make_base_repo("grow");

    // Commit a planted extra entry in all three debt files at HEAD.
    write_file(
        &repo.join("lean_only_debt.json"),
        "{\"schema\": \"umst_lean_only_debt_v1\", \"entries\": [{\"file\": \"Lean/Laws.lean\", \"kind\": \"theorem\", \"name\": \"law_a\"}, {\"file\": \"Lean/Laws.lean\", \"kind\": \"theorem\", \"name\": \"law_b\"}, {\"file\": \"Lean/Laws.lean\", \"kind\": \"theorem\", \"name\": \"law_planted\"}]}\n",
    );
    write_file(
        &repo.join("unwired_debt.json"),
        "{\"schema\": \"umst_unwired_debt_v1\", \"entries\": [{\"id\": \"laws.planted_unwired\"}]}\n",
    );
    write_file(
        &repo.join("twin_debt.json"),
        "{\"schema\": \"umst_twin_debt_v1\", \"entries\": [{\"id\": \"laws.a\"}, {\"id\": \"laws.b\"}, {\"id\": \"laws.planted_twin\"}]}\n",
    );
    git(&repo, &["add", "-A"]);
    git(&repo, &["commit", "-q", "-m", "plant debt growth"]);

    // Run coverage WITHOUT --diff.
    let args: Vec<String> = ["coverage", "--root", &repo.display().to_string()]
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    let out = run(&args, Path::new("/"));
    assert_ne!(
        out.code, 0,
        "committed debt growth without --diff must exit non-zero; stdout={} stderr={}",
        out.stdout, out.stderr
    );
    assert!(
        out.stderr.contains("DebtGrew"),
        "stderr must name DebtGrew: {}",
        out.stderr
    );
    assert!(
        out.stderr.contains("UnwiredDebtGrew"),
        "stderr must name UnwiredDebtGrew: {}",
        out.stderr
    );
    assert!(
        out.stderr.contains("TwinDebtGrew"),
        "stderr must name TwinDebtGrew: {}",
        out.stderr
    );

    let _ = std::fs::remove_dir_all(&repo);
}

#[test]
fn committed_debt_shrink_and_single_commit_root_fixture_pass_without_diff() {
    let repo = make_base_repo("shrink");

    // Single-commit root fixture passes without --diff.
    let args: Vec<String> = ["coverage", "--root", &repo.display().to_string()]
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    let base_out = run(&args, Path::new("/"));
    assert_eq!(
        base_out.code, 0,
        "single-commit root fixture must pass without --diff; stdout={} stderr={}",
        base_out.stdout, base_out.stderr
    );

    // Commit a legitimate debt shrink (removing law_b from Lean, parity, and debt).
    write_file(&repo.join("Lean/Laws.lean"), "theorem law_a : True := trivial\n");
    let shrunk_doc = json!({
        "schema": "umst_formal_parity_v1",
        "contract_modules": [],
        "max_absent": 0,
        "statements": [
            {
                "id": "laws.a",
                "statement": "law a",
                "lean": {"name": "law_a", "file": "Lean/Laws.lean", "twin_kind": "Proved"},
                "coq": {"name": "law_a", "file": "Coq/Laws.v", "twin_kind": "Proved"},
                "agda": {"name": "law-a", "file": "Agda/Laws.agda", "twin_kind": "Proved"},
                "haskell": {"name": "law_a", "file": "Haskell/Laws.hs", "twin_kind": "Spec"},
                "consumer": {"absent": {"cell": "FIXTURE-CELL"}}
            }
        ]
    });
    write_file(
        &repo.join("formal_parity.json"),
        &(serde_json::to_string_pretty(&shrunk_doc).expect("render parity") + "\n"),
    );
    write_file(
        &repo.join("lean_only_debt.json"),
        "{\"schema\": \"umst_lean_only_debt_v1\", \"entries\": [{\"file\": \"Lean/Laws.lean\", \"kind\": \"theorem\", \"name\": \"law_a\"}]}\n",
    );
    write_file(
        &repo.join("twin_debt.json"),
        "{\"schema\": \"umst_twin_debt_v1\", \"entries\": [{\"id\": \"laws.a\"}]}\n",
    );
    git(&repo, &["add", "-A"]);
    git(&repo, &["commit", "-q", "-m", "shrink debt"]);

    let shrink_out = run(&args, Path::new("/"));
    assert_eq!(
        shrink_out.code, 0,
        "committed debt shrink must pass without --diff; stdout={} stderr={}",
        shrink_out.stdout, shrink_out.stderr
    );

    let _ = std::fs::remove_dir_all(&repo);

    // Single-commit shallow fixture with unreachable generated_from != HEAD refuses AbsentBaseForDebtCheck.
    let shallow = make_base_repo("shallow");
    write_file(
        &shallow.join("lean_only_debt.json"),
        "{\"schema\": \"umst_lean_only_debt_v1\", \"generated_from\": \"deadbeefdeadbeefdeadbeefdeadbeefdeadbeef\", \"entries\": [{\"file\": \"Lean/Laws.lean\", \"kind\": \"theorem\", \"name\": \"law_a\"}, {\"file\": \"Lean/Laws.lean\", \"kind\": \"theorem\", \"name\": \"law_b\"}]}\n",
    );
    let shallow_args: Vec<String> = ["coverage", "--root", &shallow.display().to_string()]
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    let shallow_out = run(&shallow_args, Path::new("/"));
    assert_ne!(shallow_out.code, 0, "shallow unreadable generated_from must refuse");
    assert!(
        shallow_out.stderr.contains("AbsentBaseForDebtCheck"),
        "stderr must name AbsentBaseForDebtCheck: {}",
        shallow_out.stderr
    );
    let _ = std::fs::remove_dir_all(&shallow);
}

#[test]
fn symlinked_workspace_crates_resolve_identically_to_real_directories() {
    let repo = make_base_repo("symlink-repo");
    // Point laws.a at a consumer crate in the workspace.
    let mut doc: Value = serde_json::from_str(
        &std::fs::read_to_string(repo.join("formal_parity.json")).expect("read parity"),
    )
    .expect("parse parity");
    doc["statements"][0]["consumer"] =
        json!({"crate": "fixture-kernel", "item": "LAW_A_BOUND"});
    write_file(
        &repo.join("formal_parity.json"),
        &(serde_json::to_string_pretty(&doc).expect("render parity") + "\n"),
    );

    // Real crate outside the workspace, linked into ws/umst/ via symlink, plus a symlink loop.
    let scratch = std::env::temp_dir().join(format!(
        "formal-parity-symlink-ws-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&scratch);
    let real_crate = scratch.join("real-kernel");
    write_file(
        &real_crate.join("Cargo.toml"),
        "[package]\nname = \"fixture-kernel\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    write_file(
        &real_crate.join("src/lib.rs"),
        "pub const LAW_A_BOUND: u64 = 1;\n",
    );

    let ws = scratch.join("ws");
    std::fs::create_dir_all(ws.join("umst")).expect("create ws/umst");
    symlink(&real_crate, ws.join("umst/fixture-kernel")).expect("symlink crate dir");
    symlink(ws.join("umst"), ws.join("umst/loop-back")).expect("symlink cycle");
    git(&ws, &["init", "-q"]);
    git(&ws, &["config", "user.email", "test@example.invalid"]);
    git(&ws, &["config", "user.name", "fixture"]);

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
        "symlinked workspace crate must resolve cleanly; stdout={} stderr={}",
        out.stdout, out.stderr
    );
    assert!(
        out.stdout.contains("consumers resolved against 1 workspace crates"),
        "expected 1 workspace crate resolved via symlink: {}",
        out.stdout
    );

    let _ = std::fs::remove_dir_all(&repo);
    let _ = std::fs::remove_dir_all(&scratch);
}
