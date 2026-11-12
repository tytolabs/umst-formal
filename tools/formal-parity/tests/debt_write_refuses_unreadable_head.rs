// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! `coverage --write-debt` records the commit its debt list is generated from: a tree outside any git repository is
//! refused HeadUnreadable and writes no debt list, and a committed tree records its HEAD as `generated_from`.

use formal_parity::run;
use std::path::{Path, PathBuf};
use std::process::Command;

const LAKEFILE: &str = "import Lake\nopen Lake DSL\n\npackage fixture where\n\n@[default_target]\nlean_lib Fix where\n  roots := #[`Main]\n  srcDir := \".\"\n";
const MAIN: &str = "theorem law_one : 1 = 1 := rfl\n";
const PARITY: &str = r#"{"schema": "umst_formal_parity_v1", "statements": []}"#;

fn write(root: &Path, rel: &str, text: &str) {
    let p = root.join(rel);
    std::fs::create_dir_all(p.parent().expect("a fixture path has a parent")).expect("fixture directory");
    std::fs::write(p, text).expect("fixture file");
}

/// A formal tree with one Lean-only theorem and no debt list, outside any git repository.
fn tree(tag: &str) -> PathBuf {
    let root = std::env::temp_dir().join(format!("debt-head-{tag}-{}", std::process::id()));
    assert!(!root.exists(), "fixture {} already exists", root.display());
    write(&root, "Lean/lakefile.lean", LAKEFILE);
    write(&root, "Lean/Main.lean", MAIN);
    write(&root, "formal_parity.json", PARITY);
    write(&root, "umst.toml", "name = \"fixture/workspace\"\npath = \"umst/umst-formal\"\n");
    root
}

fn git(root: &Path, args: &[&str]) -> String {
    let out = Command::new("git")
        .arg("-C")
        .arg(root)
        .args(["-c", "user.name=fixture", "-c", "user.email=fixture@localhost", "-c", "commit.gpgsign=false"])
        .args(args)
        .output()
        .expect("git runs");
    assert!(out.status.success(), "git {args:?} failed in the fixture");
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

fn write_debt(root: &Path) -> (i32, String, String) {
    let args = ["coverage", "--root", &root.display().to_string(), "--write-debt"].map(String::from);
    let out = run(&args, Path::new("/"));
    (out.code, out.stdout, out.stderr)
}

#[test]
fn a_tree_outside_git_is_refused_and_writes_no_debt_list() {
    let root = tree("outside");
    // The fixture must sit outside every repository, or the refusal it tests cannot arise.
    let probe = Command::new("git").arg("-C").arg(&root).args(["rev-parse", "--git-dir"]).output().expect("git runs");
    assert!(!probe.status.success(), "the temporary directory {} lies inside a git repository", root.display());
    let (code, stdout, stderr) = write_debt(&root);
    assert_eq!(code, 2, "a refusal: {stdout}{stderr}");
    assert!(stderr.contains("HeadUnreadable"), "the refusal is typed: {stderr}");
    assert!(!root.join("lean_only_debt.json").exists(), "nothing is written");
    std::fs::remove_dir_all(&root).expect("fixture removed");
}

#[test]
fn a_committed_tree_records_its_head_as_generated_from() {
    let root = tree("committed");
    git(&root, &["init", "-q"]);
    git(&root, &["add", "-A"]);
    git(&root, &["commit", "-q", "-m", "fixture base"]);
    let head = git(&root, &["rev-parse", "HEAD"]);
    let (_, stdout, stderr) = write_debt(&root);
    let text = std::fs::read_to_string(root.join("lean_only_debt.json"))
        .unwrap_or_else(|e| panic!("the debt list is written ({e}): {stdout}{stderr}"));
    let doc: serde_json::Value = serde_json::from_str(&text).expect("the debt list is JSON");
    assert_eq!(doc["generated_from"].as_str(), Some(head.as_str()));
    std::fs::remove_dir_all(&root).expect("fixture removed");
}

#[test]
fn write_rows_outside_git_is_refused_and_leaves_the_manifest() {
    let root = tree("rows");
    let args = ["coverage", "--root", &root.display().to_string(), "--write-rows"].map(String::from);
    let out = run(&args, Path::new("/"));
    assert_eq!(out.code, 2, "a refusal: {}{}", out.stdout, out.stderr);
    assert!(out.stderr.contains("HeadUnreadable"), "the refusal is typed: {}", out.stderr);
    let manifest = std::fs::read_to_string(root.join("formal_parity.json")).expect("the manifest stands");
    assert_eq!(manifest, PARITY, "the manifest is not rewritten");
    std::fs::remove_dir_all(&root).expect("fixture removed");
}
