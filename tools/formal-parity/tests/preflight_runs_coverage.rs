// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! The repository lane of `workspace/bin/formal_preflight.sh` runs `formal-parity coverage`: a fixture repository
//! with a Lean theorem that has no row and no debt entry fails the lane naming it, and one with a proving row passes.

use std::path::{Path, PathBuf};
use std::process::Command;

const LAKEFILE: &str = r#"import Lake
open Lake DSL

package fixture where

/- A library outside the default targets: its theorems are not built by `lake build`. -/
lean_lib Extra where
  roots := #[`Extra]
  srcDir := "."

@[default_target]
lean_lib Fix where
  roots := #[`Main]
  globs := #[`Laws.+]
  srcDir := "."
"#;

const MAIN: &str = "import Fix.Sub\nimport Mathlib.Data.Real.Basic\n\ntheorem twin_ok : True := trivial\n";
const SUB: &str = "-- theorem commented_out : True := trivial\ndef IsGood (n : Nat) : Prop := n = n\n";
const LAW: &str = "theorem law_one : 1 = 1 := rfl\n";
const EXTRA: &str = "theorem not_built : True := trivial\n";
const COQ: &str = "Theorem twin_ok : True.\nProof. exact I. Qed.\n\nDefinition IsGood (n : nat) : Prop := n = n.\n";
const AGDA: &str = "module Twins where\nopen import Agda.Builtin.Unit\n\ntwin-ok : ⊤\ntwin-ok = tt\n";
const HASKELL: &str = "{-# LANGUAGE TypeOperators #-}\nmodule Twins where\nimport Data.Type.Equality\n\ntwin_ok :: Int :~: Int\ntwin_ok = Refl\n\nisGood :: Int -> Bool\nisGood n = n == n\n";

fn parity(consumer: bool) -> String {
    let consumer = if consumer {
        r#""consumer": {"crate": "fixture-rt", "item": "fixture_rt::TWIN_OK"}"#
    } else {
        r#""consumer": {"absent": {"cell": "FIXTURE-TWIN-OK-WIRING"}}"#
    };
    format!(
        r#"{{"schema": "umst_formal_parity_v1", "contract_modules": [], "max_absent": 0, "statements": [
  {{"id": "twin_ok", "statement": "True",
    "lean": {{"name": "Fix.twin_ok", "file": "Lean/Main.lean", "twin_kind": "Proved"}},
    "coq": {{"name": "twin_ok", "file": "Coq/Twins.v", "twin_kind": "Proved"}},
    "agda": {{"name": "Twins.twin-ok", "file": "Agda/Twins.agda", "twin_kind": "Proved"}},
    "haskell": {{"name": "twin_ok", "file": "Haskell/Twins.hs", "twin_kind": "Proved"}}, {consumer}}}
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
        .args([
            "-c",
            "user.name=fixture",
            "-c",
            "user.email=fixture@localhost",
            "-c",
            "commit.gpgsign=false",
        ])
        .args(args)
        .status()
        .expect("git runs")
        .success();
    assert!(ok, "git {args:?} failed in the fixture");
}


const DEBT_FIXTURE: &str = r#"{"schema": "umst_lean_only_debt_v1", "generated_from": "fixture", "entries": [{"file": "Lean/Fix/Sub.lean", "name": "IsGood", "kind": "def_prop"}, {"file": "Lean/Laws/One.lean", "name": "law_one", "kind": "theorem"}]}"#;

fn fixture(tag: &str, extra_theorem: bool) -> PathBuf {
    let root = std::env::temp_dir().join(format!("preflight-coverage-{tag}-{}", std::process::id()));
    assert!(!root.exists(), "fixture {} already exists", root.display());
    // formal-parity names a formal repository by the path its committed umst.toml declares and refuses a root
    // without one (RepoIdentityUndeclared), so the fixture declares the path of the repository it stands for.
    write(&root, "umst.toml", "name = \"fixture/umst-formal\"\npath = \"umst/umst-formal\"\n");
    write(&root, "Lean/lakefile.lean", LAKEFILE);
    write(&root, "Lean/Main.lean", MAIN);
    write(&root, "Lean/Fix/Sub.lean", SUB);
    let law = if extra_theorem { format!("{LAW}theorem planted_lean_only : True := trivial\n") } else { LAW.to_string() };
    write(&root, "Lean/Laws/One.lean", &law);
    write(&root, "Coq/Twins.v", COQ);
    write(&root, "Agda/Twins.agda", AGDA);
    write(&root, "Haskell/Twins.hs", HASKELL);
    write(&root, "formal_parity.json", &parity(false));
    write(&root, "lean_only_debt.json", DEBT_FIXTURE);
    git(&root, &["init", "-q"]);
    git(&root, &["add", "-A"]);
    git(&root, &["commit", "-q", "-m", "fixture base"]);
    root
}

/// The preflight of the fixture at its own HEAD: no language changed, so the repository lane is the one that runs.
fn preflight(root: &Path) -> (i32, String) {
    let script = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../../workspace/bin/formal_preflight.sh");
    let out = Command::new("bash")
        .arg(script)
        .arg(root)
        .arg("HEAD")
        .output()
        .expect("bash runs the preflight");
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    (out.status.code().unwrap_or(-1), text)
}

#[test]
fn a_lean_theorem_with_no_row_and_no_debt_fails_the_repository_lane_naming_it() {
    let root = fixture("planted", true);
    let (code, text) = preflight(&root);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("LeanOnlyAdded: Lean/Laws/One.lean: theorem planted_lean_only"), "{text}");
    assert!(text.contains("FAIL Repository"), "{text}");
}

#[test]
fn a_repository_whose_declarations_are_admitted_or_listed_passes_the_lane() {
    let root = fixture("clean", false);
    let (code, text) = preflight(&root);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("-- coverage (formal-parity coverage)"), "{text}");
    assert!(text.contains("PASS Repository"), "{text}");
}

#[test]
fn a_repository_without_its_identity_fails_the_lane_printing_the_refusal() {
    let root = fixture("undeclared", false);
    std::fs::remove_file(root.join("umst.toml")).expect("the fixture declares its identity");
    git(&root, &["commit", "-q", "-a", "-m", "the identity removed"]);
    let (code, text) = preflight(&root);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("formal-parity: RepoIdentityUndeclared"), "{text}");
    assert!(text.contains("FAIL Repository"), "{text}");
}
