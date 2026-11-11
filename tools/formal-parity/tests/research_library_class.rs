// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! The research class of the Lean coverage ratchet: a declaration under a path of `research_libraries.json` is
//! counted apart, is never refused as Lean-only, and is refused when a four-language row names it.

use formal_parity::run;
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


const MAIN: &str = "theorem twin_ok : True := trivial\n";
const RESEARCH: &str = "theorem integral_corollary : True := trivial\n";
const PARITY: &str = r#"{"schema": "umst_formal_parity_v1", "contract_modules": [], "max_absent": 0, "statements": []}"#;
const RESEARCH_LIST: &str = r#"{"schema": "umst_research_libraries_v1", "rule": "fixture", "paths": ["Lean/Laws/Research"]}"#;
const DEBT: &str = r#"{"schema": "umst_lean_only_debt_v1", "generated_from": "fixture", "entries": [{"file": "Lean/Main.lean", "name": "twin_ok", "kind": "theorem"}]}"#;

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

fn fixture(tag: &str, parity: &str) -> PathBuf {
    let root = std::env::temp_dir().join(format!("lean-research-{tag}-{}", std::process::id()));
    assert!(!root.exists(), "fixture {} already exists", root.display());
    write(&root, "umst.toml", "path = \"umst/umst-formal\"\n");
    write(&root, "Lean/lakefile.lean", LAKEFILE);
    write(&root, "Lean/Main.lean", MAIN);
    write(&root, "Lean/Laws/Research/R.lean", RESEARCH);
    write(&root, "formal_parity.json", parity);
    write(&root, "research_libraries.json", RESEARCH_LIST);
    write(&root, "lean_only_debt.json", DEBT);
    git(&root, &["init", "-q"]);
    git(&root, &["add", "-A"]);
    git(&root, &["commit", "-q", "-m", "fixture base"]);
    root
}

fn coverage_of(root: &Path) -> (i32, String, String) {
    let args = vec!["coverage".to_string(), "--root".to_string(), root.display().to_string()];
    let out = run(&args, Path::new("/"));
    (out.code, out.stdout, out.stderr)
}

#[test]
fn a_research_declaration_is_counted_apart_and_never_refused_as_lean_only() {
    let root = fixture("class", PARITY);
    let (code, stdout, stderr) = coverage_of(&root);
    assert_eq!(code, 0, "{stdout}{stderr}");
    assert!(stdout.contains("research class 1"), "{stdout}");
    assert!(!stderr.contains("LeanOnlyAdded"), "{stderr}");
}

#[test]
fn a_row_that_names_a_research_declaration_is_refused() {
    let parity = r#"{"schema": "umst_formal_parity_v1", "contract_modules": [], "max_absent": 0, "statements": [
  {"id": "research_used", "statement": "True",
   "lean": {"name": "integral_corollary", "file": "Lean/Laws/Research/R.lean", "twin_kind": "Proved"},
   "coq": {"name": "x", "file": "Coq/X.v", "twin_kind": "Proved"},
   "agda": {"name": "x", "file": "Agda/X.agda", "twin_kind": "Proved"},
   "haskell": {"name": "x", "file": "Haskell/X.hs", "twin_kind": "Proved"}}
]}"#;
    let root = fixture("used", parity);
    let (code, _, stderr) = coverage_of(&root);
    assert_eq!(code, 1);
    assert!(
        stderr.contains("ResearchDeclarationUsed: Lean/Laws/Research/R.lean: integral_corollary"),
        "{stderr}"
    );
}
