// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! The Lean coverage ratchet: a Lean-only declaration of a default lake target is refused unless the debt list
//! holds it, the debt list may only shrink, a changed statement needs its twins in the same diff, a twin that does
//! not prove is refused, and `--require-clean` names every declaration short of four proving twins and a consumer.

use formal_parity::coverage::{default_targets, lean_declarations, twin_kind, DeclKind, ModuleGlob, TwinKind};
use formal_parity::{check_parity, formal_root, run};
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
    // The fixture is its own workspace, so a consumer crate resolves against it whatever directory holds the
    // temporary root (a host scratch directory above may hold a `workspace/ops` and no crates; the workspace is the git toplevel holding
    // `umst.toml`).
    write(&root, "umst.toml", "name = \"fixture/workspace\"\npath = \"umst/umst-formal\"\n");
    write(&root, "umst/fixture-rt/Cargo.toml", "[package]\nname = \"fixture-rt\"\nversion = \"0.0.0\"\nedition = \"2021\"\n");
    write(&root, "umst/fixture-rt/src/fixture_rt.rs", "pub const TWIN_OK: u8 = 1;\n");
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

#[test]
fn the_base_fixture_passes_and_counts_only_default_target_declarations() {
    let root = fixture("base");
    let (code, stdout, stderr) = coverage_of(&root, &[]);
    assert_eq!(code, 0, "{stdout}{stderr}");
    assert!(
        stdout.contains("3 declarations (theorem 2, lemma 0, axiom 0, instance 0, def_prop 1"),
        "the enumerator reads Main, Fix.Sub and Laws.One, not Extra and not the comment: {stdout}"
    );
    assert!(stdout.contains("admitted by a proving four-language row 1"), "{stdout}");
    assert!(stdout.contains("Lean-only debt 2"), "{stdout}");
}

#[test]
fn a_planted_lean_only_theorem_passes_check_parity_and_is_refused_by_coverage() {
    let root = fixture("planted");
    write(
        &root,
        "Lean/Laws/One.lean",
        &format!("{LAW}theorem planted_lean_only : True := trivial\n"),
    );
    let doc: serde_json::Value = serde_json::from_str(&parity(false)).expect("fixture parity is JSON");
    let read = |rel: &str| std::fs::read_to_string(root.join(rel)).map_err(|e| e.to_string());
    let old = check_parity(&doc, &read).expect("check_parity reads the fixture");
    assert!(
        old.faults.is_empty(),
        "the old check reads contract_modules only: {:?}",
        old.faults
    );
    let (code, _, stderr) = coverage_of(&root, &[]);
    assert_eq!(code, 1);
    assert!(
        stderr.contains("LeanOnlyAdded: Lean/Laws/One.lean: theorem planted_lean_only"),
        "{stderr}"
    );
}

#[test]
fn a_name_appended_to_the_debt_list_yields_debt_grew() {
    let root = fixture("debt-grew");
    write(
        &root,
        "Lean/Laws/One.lean",
        &format!("{LAW}theorem planted_lean_only : True := trivial\n"),
    );
    let mut grown = BASE_DEBT.to_vec();
    grown.push(("Lean/Laws/One.lean", "planted_lean_only", "theorem"));
    write(&root, "lean_only_debt.json", &debt(&grown));
    let (code, _, stderr) = coverage_of(&root, &[]);
    assert_eq!(code, 1);
    assert!(
        stderr.contains("DebtGrew: Lean/Laws/One.lean: theorem planted_lean_only"),
        "{stderr}"
    );
    assert!(
        !stderr.contains("LeanOnlyAdded"),
        "the listed name is debt, not unlisted: {stderr}"
    );
}

#[test]
fn a_changed_statement_without_its_twins_in_the_diff_yields_twin_missing() {
    let root = fixture("twin-missing");
    write(
        &root,
        "Lean/Main.lean",
        &MAIN.replace("theorem twin_ok : True", "theorem twin_ok : True ∧ True"),
    );
    let (code, _, stderr) = coverage_of(&root, &["--diff", "HEAD"]);
    assert_eq!(code, 1);
    for language in ["coq", "agda", "haskell"] {
        assert!(
            stderr.contains(&format!("TwinMissing: Lean/Main.lean: twin_ok has no {language} twin")),
            "{language}: {stderr}"
        );
    }
    write(&root, "Coq/Twins.v", &format!("{COQ}\n"));
    write(&root, "Agda/Twins.agda", &format!("{AGDA}\n"));
    write(&root, "Haskell/Twins.hs", &format!("{HASKELL}\n"));
    let (code, stdout, stderr) = coverage_of(&root, &["--diff", "HEAD"]);
    assert_eq!(code, 0, "the twins are in the diff: {stdout}{stderr}");
}

#[test]
fn a_proof_edit_that_keeps_the_statement_needs_no_twins() {
    let root = fixture("proof-edit");
    write(&root, "Lean/Main.lean", &MAIN.replace(":= trivial", ":= by trivial"));
    let (code, stdout, stderr) = coverage_of(&root, &["--diff", "HEAD"]);
    assert_eq!(code, 0, "{stdout}{stderr}");
}

#[test]
fn a_planted_axiom_is_enumerated_and_refused() {
    let decls = lean_declarations("Lean/Main.lean", "axiom planted_ax : True\n").expect("the scanner compiles");
    assert_eq!(decls.len(), 1);
    assert_eq!(decls[0].kind, DeclKind::Axiom);
    let root = fixture("axiom");
    write(&root, "Lean/Laws/One.lean", &format!("{LAW}axiom planted_ax : True\n"));
    let (code, _, stderr) = coverage_of(&root, &[]);
    assert_eq!(code, 1);
    assert!(
        stderr.contains("LeanOnlyAdded: Lean/Laws/One.lean: axiom planted_ax"),
        "{stderr}"
    );
}

#[test]
fn every_kind_that_can_state_a_proposition_is_enumerated() {
    let text = "@[simp] protected theorem a : True := trivial\nlemma b : True := trivial\ninstance inst : Inhabited Nat := ⟨0⟩\ninstance : Inhabited Bool := ⟨true⟩\nexample : 1 = 1 := rfl\ndef P (n : Nat) : Prop := True\nabbrev Q : Nat → Prop := fun _ => True\ndef notProp (n : Nat) : Nat := n\nstructure S where\n  x : Nat\n";
    let kinds: Vec<(DeclKind, String)> = lean_declarations("F.lean", text)
        .expect("the scanner compiles")
        .into_iter()
        .map(|d| (d.kind, d.name))
        .collect();
    assert_eq!(
        kinds,
        vec![
            (DeclKind::Theorem, "a".to_string()),
            (DeclKind::Lemma, "b".to_string()),
            (DeclKind::Instance, "inst".to_string()),
            (DeclKind::Instance, "instance : Inhabited Bool".to_string()),
            (DeclKind::Example, "example : 1 = 1".to_string()),
            (DeclKind::DefProp, "P".to_string()),
            (DeclKind::AbbrevProp, "Q".to_string()),
        ]
    );
}

#[test]
fn a_twin_ending_in_admitted_is_refused_as_not_proving() {
    let admitted = "Theorem twin_ok : True.\nProof. Admitted.\n";
    assert_eq!(
        twin_kind("coq", "twin_ok", admitted).expect("the scanner compiles"),
        Some(TwinKind::AxiomBacked {
            axioms: vec!["Admitted".to_string()]
        })
    );
    let root = fixture("admitted");
    write(
        &root,
        "Coq/Twins.v",
        &COQ.replace("Proof. exact I. Qed.", "Proof. Admitted."),
    );
    let (code, _, stderr) = coverage_of(&root, &[]);
    assert_eq!(code, 1);
    assert!(
        stderr.contains("TwinNotProving: Lean/Main.lean: twin_ok: the coq twin is AxiomBacked{Admitted}"),
        "{stderr}"
    );
}

#[test]
fn postulates_axioms_and_properties_are_twins_that_do_not_prove() {
    let agda = "module M where\npostulate\n  lem : Set\n\nuses : Set\nuses = lem\n";
    assert_eq!(
        twin_kind("agda", "M.uses", agda).expect("the scanner compiles"),
        Some(TwinKind::AxiomBacked {
            axioms: vec!["lem".to_string()]
        })
    );
    let coq = "Axiom ax : False.\nTheorem t : False.\nProof. exact ax. Qed.\n";
    assert_eq!(
        twin_kind("coq", "t", coq).expect("the scanner compiles"),
        Some(TwinKind::AxiomBacked {
            axioms: vec!["ax".to_string()]
        })
    );
    let hs = "prop_t :: Int -> Bool\nprop_t n = n == n\n";
    assert_eq!(
        twin_kind("haskell", "prop_t", hs).expect("the scanner compiles"),
        Some(TwinKind::Property)
    );
    assert!(!TwinKind::Property.carries(DeclKind::Theorem));
    assert!(TwinKind::Spec.carries(DeclKind::DefProp));
    assert!(!TwinKind::Spec.carries(DeclKind::Theorem));
}

#[test]
fn require_clean_names_a_lean_only_declaration_and_passes_a_fully_twinned_file() {
    let root = fixture("require-clean");
    let (code, _, stderr) = coverage_of(&root, &["--require-clean", "Lean/Laws"]);
    assert_eq!(code, 1);
    assert!(
        stderr.contains("NotClean: Lean/Laws/One.lean: law_one: no four-language row"),
        "{stderr}"
    );
    let (code, _, stderr) = coverage_of(&root, &["--require-clean", "Lean/Main.lean"]);
    assert_eq!(code, 1, "the twinned row names no consumer yet");
    assert!(stderr.contains("row twin_ok names no consumer item"), "{stderr}");
    write(&root, "formal_parity.json", &parity(true));
    let (code, stdout, stderr) = coverage_of(&root, &["--require-clean", "Lean/Main.lean"]);
    assert_eq!(code, 0, "{stdout}{stderr}");
    let (code, _, stderr) = coverage_of(&root, &["--require-clean", "Lean/Nowhere"]);
    assert_eq!(code, 1);
    assert!(stderr.contains("RequireCleanEmpty: Lean/Nowhere"), "{stderr}");
}

#[test]
fn write_debt_only_removes_paid_entries() {
    let root = fixture("write-debt");
    write(
        &root,
        "Lean/Laws/One.lean",
        "theorem planted_lean_only : True := trivial\n",
    );
    let (code, stdout, _) = coverage_of(&root, &["--write-debt"]);
    assert_eq!(code, 1, "the unlisted theorem is refused and not written");
    assert!(
        stdout.contains("with 1 entries"),
        "law_one is gone, IsGood stays: {stdout}"
    );
    let written = std::fs::read_to_string(root.join("lean_only_debt.json")).expect("the debt list is written");
    assert!(written.contains("IsGood") && !written.contains("law_one") && !written.contains("planted_lean_only"));
}

#[test]
fn the_lakefile_reader_takes_default_targets_only() {
    let targets = default_targets(LAKEFILE).expect("the fixture has a default target");
    assert_eq!(targets.len(), 1);
    assert_eq!(targets[0].name, "Fix");
    assert_eq!(
        targets[0].globs,
        vec![
            ModuleGlob::One("Main".to_string()),
            ModuleGlob::Tree("Laws".to_string())
        ]
    );
}

#[test]
fn both_formal_repositories_hold_their_committed_debt_lists() {
    let formal = formal_root();
    let siblings = formal.parent().expect("umst-formal has a parent");
    for repo in [formal.clone(), siblings.join("umst-formal-double-slit")] {
        let (code, stdout, stderr) = coverage_of(&repo, &[]);
        assert_eq!(code, 0, "{}: {stdout}{stderr}", repo.display());
        assert!(stdout.contains("refused 0"), "{stdout}");
    }
}
