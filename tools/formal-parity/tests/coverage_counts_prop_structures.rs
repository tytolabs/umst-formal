// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! The coverage census counts a `structure … : Prop` as a declaration, and the ratchet admits one recorded
//! re-baseline when the definition widens: the debt list gains the newly counted entries once, in a row stamped by
//! ucrs with its count, and any later rise is refused as before.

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

fn debt(entries: &[(&str, &str, &str)]) -> String {
    let rows: Vec<String> = entries
        .iter()
        .map(|(f, n, k)| format!(r#"{{"file": "{f}", "name": "{n}", "kind": "{k}"}}"#))
        .collect();
    format!(
        r#"{{"schema": "umst_lean_only_debt_v1", "generated_from": "fixture", "entries": [{}]}}"#,
        rows.join(", ")
    )
}

/// The base debt of the fixture: every declaration of the default targets that is not admitted.
const BASE_DEBT: [(&str, &str, &str); 2] = [
    ("Lean/Fix/Sub.lean", "IsGood", "def_prop"),
    ("Lean/Laws/One.lean", "law_one", "theorem"),
];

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

/// A fixture repository committed once, with its debt list at the base.
fn fixture(tag: &str) -> PathBuf {
    let root = std::env::temp_dir().join(format!("lean-coverage-{tag}-{}", std::process::id()));
    assert!(!root.exists(), "fixture {} already exists", root.display());
    write(&root, "umst.toml", "path = \"umst/umst-formal\"\n");
    write(&root, "Lean/lakefile.lean", LAKEFILE);
    write(&root, "Lean/Main.lean", MAIN);
    write(&root, "Lean/Fix/Sub.lean", SUB);
    write(&root, "Lean/Laws/One.lean", LAW);
    write(&root, "Lean/Extra.lean", EXTRA);
    write(&root, "Coq/Twins.v", COQ);
    write(&root, "Agda/Twins.agda", AGDA);
    write(&root, "Haskell/Twins.hs", HASKELL);
    write(&root, "formal_parity.json", &parity(false));
    write(&root, "lean_only_debt.json", &debt(&BASE_DEBT));
    git(&root, &["init", "-q"]);
    git(&root, &["add", "-A"]);
    git(&root, &["commit", "-q", "-m", "fixture base"]);
    root
}

fn coverage_of(root: &Path, extra: &[&str]) -> (i32, String, String) {
    let mut args = vec!["coverage".to_string(), "--root".to_string(), root.display().to_string()];
    args.extend(extra.iter().map(|s| (*s).to_string()));
    let out = run(&args, Path::new("/"));
    (out.code, out.stdout, out.stderr)
}


const STAMP: &str = "415315";
const SAFE: &str = "structure Safe (n : Nat) : Prop where\n  ok : n = n\n";
const OTHER: &str = "structure Other (n : Nat) : Prop where\n  ok : n = n\n";

fn rebaselined(root: &Path) {
    let (_, stdout, _) = coverage_of(root, &["--write-debt", "--rebaseline", "structure_prop", "--ucrs-seq", STAMP]);
    assert!(stdout.contains("with 3 entries"), "two base entries and the structure: {stdout}");
}

#[test]
fn a_prop_structure_is_counted_and_refused_while_unlisted() {
    let root = fixture("prop-structure-counted");
    write(&root, "Lean/Laws/Two.lean", SAFE);
    let (code, stdout, stderr) = coverage_of(&root, &[]);
    assert_eq!(code, 1, "{stderr}");
    assert!(
        stderr.contains("LeanOnlyAdded: Lean/Laws/Two.lean: structure_prop Safe"),
        "{stderr}"
    );
    assert!(stdout.contains("4 declarations"), "{stdout}");
}

#[test]
fn the_recorded_rebaseline_admits_the_structure_once() {
    let root = fixture("prop-structure-rebaseline");
    write(&root, "Lean/Laws/Two.lean", SAFE);
    rebaselined(&root);
    let written = std::fs::read_to_string(root.join("lean_only_debt.json")).expect("the debt list is written");
    assert!(
        written.contains("\"rebaselines\"") && written.contains("structure_prop") && written.contains(STAMP),
        "{written}"
    );
    let (code, _, stderr) = coverage_of(&root, &[]);
    assert_eq!(code, 0, "the re-baseline row admits the gained entry: {stderr}");
    let (code, _, stderr) = coverage_of(&root, &["--write-debt", "--rebaseline", "structure_prop", "--ucrs-seq", STAMP]);
    assert_eq!(code, 2, "a usage refusal: {stderr}");
    assert!(stderr.contains("re-baselined already"), "{stderr}");
}

#[test]
fn a_second_prop_structure_is_refused_after_the_rebaseline() {
    let root = fixture("prop-structure-second");
    write(&root, "Lean/Laws/Two.lean", SAFE);
    rebaselined(&root);
    git(&root, &["add", "-A"]);
    git(&root, &["commit", "-q", "-m", "rebaseline recorded"]);
    write(&root, "Lean/Laws/Two.lean", &format!("{SAFE}{OTHER}"));
    let (code, _, stderr) = coverage_of(&root, &[]);
    assert_eq!(code, 1);
    assert!(stderr.contains("LeanOnlyAdded: Lean/Laws/Two.lean: structure_prop Other"), "{stderr}");
    let text = std::fs::read_to_string(root.join("lean_only_debt.json")).expect("the debt list reads");
    let grown = text.replacen(
        "\"entries\": [",
        "\"entries\": [{\"file\": \"Lean/Laws/Two.lean\", \"name\": \"Other\", \"kind\": \"structure_prop\"},",
        1,
    );
    assert_ne!(grown, text);
    write(&root, "lean_only_debt.json", &grown);
    let (code, _, stderr) = coverage_of(&root, &[]);
    assert_eq!(code, 1);
    assert!(
        stderr.contains("DebtGrew: Lean/Laws/Two.lean: structure_prop Other"),
        "the kind was re-baselined at the base, so a second entry is refused: {stderr}"
    );
}
