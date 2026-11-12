// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: AGPL-3.0-or-later
//! The Lean lane of `workspace/bin/formal_preflight.sh` names each failing check on its verdict line: a fixture whose
//! `lake build` succeeds and whose CI-closure check or workflow check fails silently prints `FAIL Lean: <check>`, and
//! one whose checks pass prints `PASS Lean`. `lake` is a stand-in on PATH that prints the success line, so no Lean
//! toolchain runs. FORMAL_PREFLIGHT_SCRIPT names a draft of the script to judge before it lands.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn write(root: &Path, rel: &str, text: &str) {
    let p = root.join(rel);
    fs::create_dir_all(p.parent().expect("a fixture path has a parent")).expect("fixture directory");
    fs::write(p, text).expect("fixture file");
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

/// A repository whose second commit changes Lean/, with the given CI-closure and workflow-check exit codes.
fn fixture(tag: &str, closure_exit: i32, workflow_check_exit: i32) -> PathBuf {
    let root = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("preflight-lean-{tag}"));
    let _ = fs::remove_dir_all(&root);
    write(&root, "Lean/lakefile.lean", "import Lake\nopen Lake DSL\npackage fixture\n");
    write(&root, "scripts/check_lean_ci_closure.py", &format!("import sys\nsys.exit({closure_exit})\n"));
    write(&root, "scripts/check_fixture_snapshot.py", &format!("import sys\nsys.exit({workflow_check_exit})\n"));
    write(
        &root,
        ".github/workflows/ci.yml",
        "jobs:\n  lean:\n    steps:\n      - name: Snapshot check\n        run: python3 scripts/check_fixture_snapshot.py\n",
    );
    write(&root, ".stand-in/lake", "#!/bin/sh\necho 'Build completed successfully.'\n");
    write(&root, ".gitignore", ".stand-in/\n");
    git(&root, &["init", "-q"]);
    git(&root, &["add", "-A"]);
    git(&root, &["commit", "-q", "-m", "fixture base"]);
    write(&root, "Lean/Law.lean", "theorem law : True := trivial\n");
    git(&root, &["add", "-A"]);
    git(&root, &["commit", "-q", "-m", "a Lean change"]);
    let lake = root.join(".stand-in/lake");
    let ok = Command::new("chmod").arg("+x").arg(&lake).status().expect("chmod runs").success();
    assert!(ok, "chmod +x {}", lake.display());
    root
}

/// The preflight of the fixture against its first commit, inside an admitted run (UMST_HEAVY_RUN_INNER).
fn preflight(root: &Path) -> (i32, String) {
    let script = std::env::var("FORMAL_PREFLIGHT_SCRIPT").map(PathBuf::from).unwrap_or_else(|_| {
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../../workspace/bin/formal_preflight.sh")
    });
    let path = format!("{}:{}", root.join(".stand-in").display(), std::env::var("PATH").unwrap_or_default());
    let out = Command::new("bash")
        .arg(script)
        .arg(root)
        .arg("HEAD~1")
        .env("PATH", path)
        .env("UMST_HEAVY_RUN_INNER", "1")
        .output()
        .expect("bash runs the preflight");
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    (out.status.code().unwrap_or(-1), text)
}

#[test]
fn a_silent_closure_failure_after_a_successful_build_is_named_on_the_verdict() {
    let (code, text) = preflight(&fixture("closure", 1, 0));
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("FAIL Lean: python3 scripts/check_lean_ci_closure.py\n"), "{text}");
}

#[test]
fn a_silent_workflow_check_failure_is_named_on_the_verdict() {
    let (code, text) = preflight(&fixture("workflow", 0, 1));
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("FAIL Lean: python3 scripts/check_fixture_snapshot.py\n"), "{text}");
}

#[test]
fn a_lane_whose_checks_pass_passes() {
    let (_, text) = preflight(&fixture("clean", 0, 0));
    assert!(text.contains("PASS Lean\n"), "{text}");
}
