// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! Differential tests against the frozen Python census scripts on live umst-formal / double-slit trees.

use formal_census::{
    build_formal_gaps_inventory, collect_lean_declaration_stats, formal_census_to_json,
    formal_root, lean_decl_stats_scan, measure_formal_census, measure_theatre_census,
    run_formal_census, run_formal_gaps, run_lean_declaration_stats, run_theatre_census,
    CommandOutput,
};
use serde_json::Value;
use std::path::{Path, PathBuf};
use std::process::Command;

fn workspace() -> PathBuf {
    formal_root()
        .parent()
        .and_then(Path::parent)
        .expect("workspace root")
        .to_path_buf()
}

struct Ran {
    code: i32,
    stdout: String,
    stderr: String,
}

fn python(cwd: &Path, script: &str, args: &[&str]) -> Ran {
    let mut cmd = Command::new("python3");
    cmd.arg("-I").arg(script);
    cmd.args(args).current_dir(cwd);
    let out = cmd.output().expect("python3 runs");
    Ran {
        code: out.status.code().unwrap_or(-1),
        stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
    }
}

fn normalize_json(s: &str) -> Value {
    serde_json::from_str(s.trim()).expect("json")
}

#[test]
fn formal_census_json_matches_python_on_committed_tree() {
    let formal = formal_root();
    let oracle = python(&formal, "scripts/formal_census.py", &["--json"]);
    assert_eq!(oracle.code, 0, "{}", oracle.stderr);
    let ours = run_formal_census(&["--json".to_string()], &formal);
    assert_eq!(ours.code, 0, "{}", ours.stderr);
    let measured = measure_formal_census(&formal).expect("census");
    let ours_json = formal_census_to_json(&measured).expect("json");
    assert_eq!(
        ours_json,
        normalize_json(&oracle.stdout),
        "formal_census --json drift"
    );
}

#[test]
fn formal_census_markdown_matches_python_on_committed_tree() {
    let formal = formal_root();
    let oracle = python(&formal, "scripts/formal_census.py", &[]);
    assert_eq!(oracle.code, 0);
    let ours = run_formal_census(&[], &formal);
    assert_eq!(ours.code, 0, "{}", ours.stderr);
    assert_eq!(
        ours.stdout.trim(),
        oracle.stdout.trim(),
        "formal_census markdown drift"
    );
}

#[test]
fn theatre_census_check_zero_on_live_tree() {
    let formal = formal_root();
    let oracle = python(&formal, "scripts/theatre_census.py", &["--check", "0"]);
    let ours = run_theatre_census(
        &["--check".to_string(), "0".to_string()],
        &formal,
    );
    assert_eq!((ours.code, ours.stdout.trim()), (oracle.code, oracle.stdout.trim()));
    assert_eq!(ours.code, 0, "{}", ours.stderr);
}

#[test]
fn theatre_census_json_matches_python_on_committed_tree() {
    let formal = formal_root();
    let oracle = python(&formal, "scripts/theatre_census.py", &["--json"]);
    assert_eq!(oracle.code, 0);
    let ours = run_theatre_census(&["--json".to_string()], &formal);
    assert_eq!(ours.code, 0, "{}", ours.stderr);
    assert_eq!(
        normalize_json(&ours.stdout),
        normalize_json(&oracle.stdout),
        "theatre_census --json drift"
    );
}

#[test]
fn lean_declaration_stats_json_matches_python() {
    let formal = formal_root();
    let oracle = python(&formal, "scripts/lean_declaration_stats.py", &["--json"]);
    let ours = run_lean_declaration_stats(&["--json".to_string()], &formal);
    assert_eq!(ours.code, oracle.code);
    let mut got: Value = normalize_json(&ours.stdout);
    let mut expected: Value = normalize_json(&oracle.stdout);
    // Drop generated_at-free paths: full structural equality on stats body.
    assert_eq!(got, expected, "lean_declaration_stats --json drift");
    let _ = (&mut got, &mut expected);
}

#[test]
fn lean_declaration_stats_snapshot_verify_on_committed_snapshot() {
    let formal = formal_root();
    let snap = "scripts/expected_lean_declaration_snapshot.json";
    let oracle = python(
        &formal,
        "scripts/lean_declaration_stats.py",
        &["--verify-snapshot", snap],
    );
    let ours = run_lean_declaration_stats(
        &[
            "--verify-snapshot".to_string(),
            snap.to_string(),
        ],
        &formal,
    );
    assert_eq!(
        (ours.code, ours.stderr.trim()),
        (oracle.code, oracle.stderr.trim()),
        "stdout={}",
        ours.stdout
    );
}

#[test]
fn formal_gaps_stdout_inventory_matches_python() {
    let ws = workspace();
    let ds = ws.join("umst/umst-formal-double-slit");
    let oracle = python(&ds, "scripts/formal_gaps.py", &["--stdout"]);
    assert_eq!(oracle.code, 0, "{}", oracle.stderr);
    let ours = run_formal_gaps(&["--stdout".to_string()], &ds);
    assert_eq!(ours.code, 0, "{}", ours.stderr);
    let mut live = normalize_json(&ours.stdout);
    let mut inv = normalize_json(&oracle.stdout);
    // generated_at differs every run — compare everything else.
    if let (Some(a), Some(b)) = (live.as_object_mut(), inv.as_object_mut()) {
        a.remove("generated_at");
        b.remove("generated_at");
    }
    assert_eq!(live, inv, "formal_gaps --stdout drift (except generated_at)");
}

#[test]
fn lean_decl_stats_heuristic_matches_python() {
    let ws = workspace();
    let ds = ws.join("umst/umst-formal-double-slit");
    let lean_root = ds.join("Lean");
    let oracle = python(
        &ds,
        "scripts/lean_decl_stats.py",
        &["--lean-root", lean_root.to_str().expect("utf8 path")],
    );
    assert_eq!(oracle.code, 0, "{}", oracle.stderr);
    let (counts, nfiles) = lean_decl_stats_scan(&lean_root).expect("scan");
    let mut lines = vec![
        format!("Lean root: {}", lean_root.display()),
        format!("Files: {nfiles}"),
    ];
    for k in counts.keys() {
        lines.push(format!("  {k}: {}", counts[k]));
    }
    let sum: usize = counts.values().sum();
    lines.push(format!("  TOTAL: {sum}"));
    let ours = lines.join("\n") + "\n";
    assert_eq!(ours, oracle.stdout, "lean_decl_stats text drift");
}

#[test]
fn library_measure_formal_census_is_nonzero() {
    let c = measure_formal_census(&formal_root()).expect("census");
    assert!(c.get("Lean").is_some_and(|l| l.proved > 0));
}

#[test]
fn library_theatre_census_empty_on_live_tree() {
    let c = measure_theatre_census(&formal_root()).expect("theatre");
    assert!(c.is_empty());
}

#[test]
fn library_collect_lean_stats_matches_snapshot_repo_field() {
    let stats = collect_lean_declaration_stats(&formal_root()).expect("stats");
    assert_eq!(stats.repo, "umst-formal");
}

#[test]
fn superseded_header_constant() {
    assert_eq!(
        formal_census::superseded_header_line(),
        "Superseded by FORMAL-CENSUS-IN-RUST"
    );
}

#[test]
fn build_formal_gaps_has_schema() {
    let ws = workspace();
    let ds = ws.join("umst/umst-formal-double-slit");
    let inv = build_formal_gaps_inventory(&ds).expect("gaps");
    assert_eq!(inv["schema"], "formal_gaps_v1");
}
