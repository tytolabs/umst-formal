// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! Proof for cell FORMAL-PARITY-CHECK-IN-RUST. The Rust checks keep a differential comparison against the frozen
//! Python scripts (the oracle, run unedited) on the committed inputs and on fixtures that plant each fault, with an
//! expected-difference row wherever the Python turns an error into a traceback; the crate's pure functions are
//! checked on their own; and the repository carries the migration: the workspace member, the CI steps, the
//! superseded headers and the shell caller.

use formal_parity::{cargo_steps, check_parity, declared, docs_lint_steps, formal_root, run, Json, ParityFault};
use serde_json::{json, Value};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

static SEQ: AtomicUsize = AtomicUsize::new(0);

/// The monorepo root (umst/umst-formal sits two levels below it).
fn workspace() -> PathBuf {
    formal_root()
        .parent()
        .and_then(Path::parent)
        .expect("workspace root")
        .to_path_buf()
}

fn fixture(label: &str) -> PathBuf {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("formal-parity-{label}-{}-{n}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("fixture dir");
    std::fs::canonicalize(&dir).expect("canonical fixture dir")
}

fn put(root: &Path, rel: &str, text: &str) {
    let path = root.join(rel);
    std::fs::create_dir_all(path.parent().expect("parent")).expect("dirs");
    std::fs::write(path, text).expect("write");
}

struct Ran {
    code: i32,
    stdout: String,
    stderr: String,
}

fn python(cwd: &Path, args: &[&str]) -> Ran {
    let out = Command::new("python3")
        .arg("-I")
        .args(args)
        .current_dir(cwd)
        .output()
        .expect("python3 runs");
    Ran {
        code: out.status.code().unwrap_or(-1),
        stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
    }
}

fn rust(cwd: &Path, args: &[&str]) -> Ran {
    let args: Vec<String> = args.iter().map(|s| (*s).to_string()).collect();
    let out = run(&args, cwd);
    Ran {
        code: out.code,
        stdout: out.stdout,
        stderr: out.stderr,
    }
}

/// The oracle's report with its closing precedent sentence, which names a path in a private repository the public
/// crate does not carry, cut back to the full stop before it: the one expected difference of the floor report.
fn without_private_precedent(report: &str) -> String {
    match report.find(" — see MaterialModel") {
        Some(at) => match report[at..].find(".\n") {
            Some(end) => format!("{}{}", &report[..at], &report[at + end..]),
            None => report.to_string(),
        },
        None => report.to_string(),
    }
}

/// The pass line of the floor report, cut back to its fixed opening. The oracle ends a passing report with a sentence
/// that the wording gate of the formal repositories (check_stale_wording) forbids, because the law is the predicate
/// SecondLaw; the Rust report states the same fact in other words, and this normalisation, applied to both reports,
/// is the one expected difference of that line.
fn with_pass_line_cut(report: &str) -> String {
    report
        .lines()
        .map(|l| {
            if l.starts_with("PASS: axiom floor holds") {
                "PASS: axiom floor holds"
            } else {
                l
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
}

fn fail_lines(stderr: &str) -> Vec<String> {
    stderr
        .lines()
        .filter(|l| l.starts_with("FAIL"))
        .map(str::to_string)
        .collect()
}

// ---- parity: the committed files ------------------------------------------------------------------------------

#[test]
fn the_summary_equals_the_frozen_script_on_both_committed_parity_files() {
    let ws = workspace();
    let formal = ws.join("umst/umst-formal");
    let double_slit = ws.join("umst/umst-formal-double-slit");
    let oracle = python(&formal, &["scripts/check_formal_parity.py", "--summary"]);
    let ours = rust(&formal, &["--summary"]);
    assert_eq!((ours.code, &ours.stdout), (oracle.code, &oracle.stdout));
    assert!(
        ours.stdout.starts_with("formal parity: ") && ours.code == 0,
        "{}",
        ours.stdout
    );
    let oracle = python(&double_slit, &["scripts/check_formal_parity.py", "--summary"]);
    let ours = rust(&ws, &["umst/umst-formal-double-slit/formal_parity.json", "--summary"]);
    assert_eq!((ours.code, &ours.stdout), (oracle.code, &oracle.stdout));
}

/// A repository of one source file per language, with statements that plant each fault of the check.
fn planted_repository() -> PathBuf {
    let root = fixture("planted");
    put(
        &root,
        "Lean/Contract.lean",
        "theorem alpha : True := trivial\ntheorem beta' : True := trivial\ndef gamma := 1\n",
    );
    put(&root, "Coq/C.v", "Theorem alpha : True.\nLemma beta' : True.\n");
    put(&root, "Agda/C.agda", "alpha : Set\nrecord Beta : Set where\n");
    put(
        &root,
        "Haskell/C.hs",
        "alpha :: Int\ndata Beta = Beta\nchecks = [(\"label\", 1)]\n",
    );
    let entry = |name: &str, file: &str| json!({"name": name, "file": file});
    let doc = json!({
        "schema": "formal_parity_v1",
        "rule": "fixture",
        "contract_modules": ["Lean/Contract.lean"],
        "max_absent": 1,
        "statements": [
            {"id": "ok.alpha", "statement": "all four", "lean": entry("alpha", "Lean/Contract.lean"),
             "coq": entry("alpha", "Coq/C.v"), "agda": entry("alpha", "Agda/C.agda"), "haskell": entry("alpha", "Haskell/C.hs")},
            {"id": "ok.beta", "statement": "primes and records", "lean": entry("beta'", "Lean/Contract.lean"),
             "coq": entry("beta'", "Coq/C.v"), "agda": entry("Beta", "Agda/C.agda"), "haskell": entry("\"label\"", "Haskell/C.hs")},
            {"id": "bad.missing_coq", "statement": "no coq entry", "lean": entry("alpha", "Lean/Contract.lean"),
             "agda": entry("alpha", "Agda/C.agda"), "haskell": entry("alpha", "Haskell/C.hs")},
            {"id": "bad.undeclared", "statement": "lean name not declared", "lean": entry("delta", "Lean/Contract.lean"),
             "coq": entry("alpha", "Coq/C.v"), "agda": entry("alpha", "Agda/C.agda"), "haskell": entry("alpha", "Haskell/C.hs")},
            {"id": "bad.prefix_only", "statement": "a prefix of a declared name does not declare it", "lean": entry("alph", "Lean/Contract.lean"),
             "coq": entry("alpha", "Coq/C.v"), "agda": entry("alpha", "Agda/C.agda"), "haskell": entry("alpha", "Haskell/C.hs")},
            {"id": "bad.unreadable_file", "statement": "file does not exist", "lean": entry("alpha", "Lean/Nowhere.lean"),
             "coq": entry("alpha", "Coq/C.v"), "agda": entry("alpha", "Agda/C.agda"), "haskell": entry("alpha", "Haskell/C.hs")},
            {"id": "absent.one", "statement": "two absent entries exceed the bound of one", "lean": entry("alpha", "Lean/Contract.lean"),
             "coq": {"absent": "no Coq form"}, "agda": {"absent": "no Agda form"}, "haskell": entry("alpha", "Haskell/C.hs")}
        ]
    });
    put(
        &root,
        "formal_parity.json",
        &serde_json::to_string_pretty(&doc).expect("json"),
    );
    std::fs::create_dir_all(root.join("scripts")).expect("scripts dir");
    std::fs::copy(
        workspace().join("umst/umst-formal/scripts/check_formal_parity.py"),
        root.join("scripts/check_formal_parity.py"),
    )
    .expect("copy the oracle");
    root
}

#[test]
fn every_planted_fault_is_reported_as_the_frozen_script_reports_it() {
    let root = planted_repository();
    let oracle = python(&root, &["scripts/check_formal_parity.py"]);
    // the oracle's `bad.unreadable_file` row reads a missing file as "not declared"
    let ours = rust(&root, &["formal_parity.json"]);
    assert_eq!(ours.code, 1);
    assert_eq!(oracle.code, 1);
    assert_eq!(
        fail_lines(&ours.stderr),
        fail_lines(&oracle.stderr),
        "faults, in the oracle's order and wording"
    );
    let lines = fail_lines(&ours.stderr);
    for expect in [
        "bad.missing_coq: no coq entry",
        "bad.undeclared: lean delta is not declared in Lean/Contract.lean",
        "bad.prefix_only: lean alph is not declared in Lean/Contract.lean",
        "bad.unreadable_file: lean alpha is not declared in Lean/Nowhere.lean",
        "Lean/Contract.lean: gamma is in no statement of formal_parity.json",
        "2 absent entries exceed max_absent 1",
    ] {
        assert!(lines.iter().any(|l| l.contains(expect)), "{expect}: {lines:?}");
    }
    assert!(
        ours.stdout.is_empty() && oracle.stdout.is_empty(),
        "a refused check prints no summary without --summary"
    );
    let with_summary = rust(&root, &["formal_parity.json", "--summary"]);
    let oracle_summary = python(&root, &["scripts/check_formal_parity.py", "--summary"]);
    assert_eq!(with_summary.stdout, oracle_summary.stdout);
    assert!(with_summary
        .stdout
        .contains("7 statements, 26 of 28 language entries present, 2 absent (bound 1)"));
}

#[test]
fn expected_differences_from_the_frozen_script_are_typed_refusals() {
    // The oracle stops with a traceback (and no FAIL line) where the document or a contract module is unreadable;
    // the Rust check returns the matching variant.
    let reader = |_: &str| Err("no such file".to_string());
    let malformed = check_parity(
        &json!({"statements": [{"id": "x", "lean": {"file": "L.lean"}}], "contract_modules": [], "max_absent": 0}),
        &reader,
    )
    .expect("report");
    assert!(
        matches!(malformed.faults.first(), Some(ParityFault::Malformed { .. })),
        "{:?}",
        malformed.faults
    );
    let no_bound =
        check_parity(&json!({"statements": [], "contract_modules": []}), &reader).expect_err("no max_absent");
    assert!(matches!(no_bound, ParityFault::Malformed { .. }));
    let unreadable = check_parity(
        &json!({"statements": [], "contract_modules": ["Lean/Gone.lean"], "max_absent": 0}),
        &reader,
    )
    .expect("report");
    assert_eq!(
        unreadable.faults,
        [ParityFault::Unreadable {
            path: "Lean/Gone.lean".into(),
            detail: "no such file".into()
        }]
    );
    // the same documents against the oracle: it exits non-zero with a traceback and no FAIL line
    let root = planted_repository();
    put(
        &root,
        "formal_parity.json",
        r#"{"statements": [], "contract_modules": ["Lean/Gone.lean"], "max_absent": 0}"#,
    );
    let oracle = python(&root, &["scripts/check_formal_parity.py"]);
    assert_ne!(oracle.code, 0);
    assert!(
        fail_lines(&oracle.stderr).is_empty() && oracle.stderr.contains("Traceback"),
        "{}",
        oracle.stderr
    );
    let ours = rust(&root, &["formal_parity.json"]);
    assert_eq!(ours.code, 1);
    assert!(ours.stderr.contains("Lean/Gone.lean cannot be read"), "{}", ours.stderr);
}

#[test]
fn declarations_are_found_per_language_and_names_end_at_a_word_boundary() {
    let lean = "@[simp] private theorem Foo.bar' : True := trivial\nnoncomputable def baz := 1\nstructure Qux where\n";
    assert!(declared("lean", "Foo.bar'", lean) && declared("lean", "bar'", lean));
    assert!(
        !declared("lean", "bar", lean),
        "a name followed by a prime is another name"
    );
    assert!(declared("lean", "baz", lean) && declared("lean", "Qux", lean) && !declared("lean", "qux", lean));
    assert!(declared("coq", "T", "Definition T := 1.\n") && !declared("coq", "T", "Definition Tx := 1.\n"));
    assert!(declared("agda", "Rec", "record Rec (A : Set) : Set where\n") && declared("agda", "f", "  f : Set\n"));
    assert!(declared("haskell", "T", "newtype T = T Int\n") && declared("haskell", "f", "f :: Int\n"));
    assert!(
        declared("haskell", "\"a b\"", "checks = [(\"a b\", 1)]\n")
            && !declared("haskell", "\"a\"", "checks = [(\"a b\", 1)]\n")
    );
    assert!(
        !declared("rust", "x", "fn x() {}\n"),
        "an unknown language declares nothing"
    );
}

// ---- the commands other cells' proofs call ----------------------------------------------------------------------

#[test]
fn statement_parity_cone_grounded_and_json_field_all_decide_as_the_inline_scripts_did() {
    let ws = workspace();
    // statement-parity: the old inline check over the committed file
    let old = "import json,sys; S=json.load(open('umst/umst-formal/formal_parity.json'))['statements']; sys.exit(0 if any(s['id'].startswith(sys.argv[1]) and all(s.get(l,{}).get('file') for l in ('lean', 'coq', 'agda', 'haskell')) for s in S) else 1)";
    for prefix in ["process.feedback", "urge", "no.such.prefix.anywhere"] {
        let oracle = python(&ws, &["-c", old, prefix]);
        let ours = rust(&ws, &["statement-parity", "--prefix", prefix]);
        assert_eq!(ours.code, oracle.code, "prefix {prefix}");
    }
    assert_eq!(rust(&ws, &["statement-parity", "--prefix", "process.feedback"]).code, 0);
    assert_eq!(
        rust(&ws, &["statement-parity", "--prefix", "no.such.prefix.anywhere"]).code,
        1
    );
    assert_eq!(
        rust(&ws, &["statement-parity"]).code,
        2,
        "a missing --prefix is a usage refusal"
    );

    // a statement that names files in only three languages is not complete
    let partial = fixture("partial");
    put(
        &partial,
        "formal_parity.json",
        r#"{"statements": [{"id": "p.a", "lean": {"file": "L"}, "coq": {"file": "C"}, "agda": {"file": "A"}, "haskell": {"absent": "none"}}, {"id": "p.b", "lean": {"file": "L"}, "coq": {"file": "C"}, "agda": {"file": "A"}, "haskell": {"file": "H"}}]}"#,
    );
    let old = "import json,sys; S=json.load(open('formal_parity.json'))['statements']; sys.exit(0 if any(s['id'].startswith(sys.argv[1]) and all(s.get(l,{}).get('file') for l in ('lean', 'coq', 'agda', 'haskell')) for s in S) else 1)";
    for (prefix, want) in [("p.a", 1), ("p.b", 0), ("p.", 0)] {
        let oracle = python(&partial, &["-c", old, prefix]);
        let ours = rust(
            &partial,
            &["statement-parity", "--prefix", prefix, "formal_parity.json"],
        );
        assert_eq!((ours.code, oracle.code), (want, want), "prefix {prefix}");
    }

    // cone-grounded
    let dir = fixture("cone");
    let rows = |grounded: bool, kind: &str, name: &str| {
        format!("{}\n", json!({"kind": kind, "grounded": grounded, "name": name}))
    };
    let old = "import json,sys; R=[json.loads(l) for l in open(sys.argv[1])]; sys.exit(0 if any(r['kind']=='theorem' and r['grounded'] and r['name'].endswith(sys.argv[2]) for r in R) else 1)";
    let cases = [
        (rows(true, "theorem", "UMST.landauerBound_secondLaw"), 0),
        (rows(false, "theorem", "UMST.landauerBound_secondLaw"), 1),
        (rows(true, "def", "UMST.landauerBound_secondLaw"), 1),
        (rows(true, "theorem", "UMST.other"), 1),
        (
            format!(
                "{}{}",
                rows(false, "theorem", "A.landauerBound_secondLaw"),
                rows(true, "theorem", "B.landauerBound_secondLaw")
            ),
            0,
        ),
    ];
    for (i, (text, want)) in cases.iter().enumerate() {
        put(&dir, &format!("o{i}.jsonl"), text);
        let file = format!("o{i}.jsonl");
        let oracle = python(&dir, &["-c", old, &file, ".landauerBound_secondLaw"]);
        let ours = rust(
            &dir,
            &["cone-grounded", &file, "--theorem-suffix", ".landauerBound_secondLaw"],
        );
        assert_eq!((ours.code, oracle.code), (*want, *want), "case {i}");
    }
    put(&dir, "bad.jsonl", "not json\n");
    assert_eq!(
        rust(&dir, &["cone-grounded", "bad.jsonl", "--theorem-suffix", "x"]).code,
        2
    );

    // json-field-all
    put(
        &dir,
        "atoms.json",
        r#"{"atoms": [{"first_ionization_energy_ev": 13.6}, {"first_ionization_energy_ev": 24.6}]}"#,
    );
    put(
        &dir,
        "gap.json",
        r#"{"atoms": [{"first_ionization_energy_ev": 13.6}, {"z": 2}]}"#,
    );
    put(&dir, "empty.json", r#"{"atoms": []}"#);
    let old = "import json,sys; A=json.load(open(sys.argv[1]))[sys.argv[2]]; sys.exit(0 if A and all(sys.argv[3] in a for a in A) else 1)";
    for (file, want) in [("atoms.json", 0), ("gap.json", 1), ("empty.json", 1)] {
        let oracle = python(&dir, &["-c", old, file, "atoms", "first_ionization_energy_ev"]);
        let ours = rust(&dir, &["json-field-all", file, "atoms", "first_ionization_energy_ev"]);
        assert_eq!((ours.code, oracle.code), (want, want), "{file}");
    }
}

// ---- the Lean gates ---------------------------------------------------------------------------------------------

#[test]
fn the_lean_axiom_census_equals_the_frozen_script_on_the_live_tree() {
    let ws = workspace();
    let out = fixture("census");
    let ours = rust(&ws, &["lean-axioms", "--census-dir", out.to_str().expect("utf8")]);
    assert_eq!(ours.code, 0, "{}{}", ours.stdout, ours.stderr);
    assert!(ours.stdout.contains("synthetic Tier-2 detection OK") && ours.stdout.contains("hygiene holds"));
    let census: Value =
        serde_json::from_str(&std::fs::read_to_string(out.join("U1_AXIOM_CENSUS.json")).expect("census"))
            .expect("json");
    let probe = "import importlib.util,json,sys\nspec=importlib.util.spec_from_file_location('m',sys.argv[1]);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)\nws=m.workspace_root();roots=m.discover_lean_roots(ws);allax=[];errs=[]\nfor r in roots:\n    ax=m.find_axioms(r)\n    for a in ax: a['repo']=str(r.relative_to(ws))\n    allax+=ax;errs+=m.classify_repo(r,ax)\nprint(json.dumps({'roots':[str(r) for r in roots],'axioms':allax,'errs':errs}))";
    let oracle = python(&ws, &["-c", probe, "umst/umst-formal/scripts/check_lean_axioms.py"]);
    assert_eq!(oracle.code, 0, "{}", oracle.stderr);
    let oracle: Value = serde_json::from_str(oracle.stdout.trim()).expect("oracle json");
    assert_eq!(
        census["lean_roots"], oracle["roots"],
        "the roots, in the oracle's order"
    );
    assert_eq!(census["axioms"], oracle["axioms"]);
    assert_eq!(oracle["errs"], json!([]));
    assert_eq!(census["tier_counts"], json!({"0": 0, "1": 0, "2": 0}));
}

#[test]
fn the_axiom_gate_refuses_what_the_frozen_script_refuses() {
    use formal_parity::{classify_repo, find_axioms, lean_scan, synthetic_tier2_gate, AxiomFault, AxiomTier};
    let files = vec![
        (PathBuf::from("Core.lean"), "/- prose\naxiom not_a_declaration : True\n-/\naxiom unexpected_one : True -- trailing\n".to_string()),
        (PathBuf::from("Crypto/Hash.lean"), "axiom hardness : True\n".to_string()),
        (PathBuf::from("Phys.lean"), "axiom physicalSecondLaw : True\n/- nested /- inner -/ still comment\naxiom hidden : True\n-/\naxiom after_nested : True\n".to_string()),
    ];
    let found = find_axioms("root", &files);
    let named: Vec<(&str, AxiomTier)> = found.iter().map(|r| (r.name.as_str(), r.tier)).collect();
    assert_eq!(
        named,
        [
            ("unexpected_one", AxiomTier::Unexpected),
            ("hardness", AxiomTier::Crypto),
            ("physicalSecondLaw", AxiomTier::Physical),
            ("after_nested", AxiomTier::Unexpected)
        ]
    );
    let faults = classify_repo("root", true, &found);
    assert!(faults.contains(&AxiomFault::PhysicalAxiomDeclared {
        lean_root: "root".into(),
        count: 1
    }));
    assert_eq!(
        faults
            .iter()
            .filter(|f| matches!(f, AxiomFault::UnexpectedAxiom { .. }))
            .count(),
        2
    );
    assert_eq!(
        synthetic_tier2_gate(),
        None,
        "the planted axiom is found and the prose is not"
    );
    // the two scanners differ on a block comment opened inside a block comment, as the two oracles do
    let src = "/- a /- b -/ c\naxiom x : True\n-/\n";
    assert!(
        lean_scan::code_lines(src).iter().all(|(_, l)| !l.contains("axiom x")),
        "nested: still inside"
    );
    assert!(
        lean_scan::comment_free_lines(src).iter().any(|l| l.contains("axiom x")),
        "flat: the first close ends it"
    );
}

#[test]
fn the_axiom_floor_matches_the_frozen_script_on_a_planted_tree() {
    let root = fixture("floor");
    put(
        &root,
        "umst/umst-formal/Lean/LandauerLaw.lean",
        "-- axiom physicalSecondLaw : commented out\naxiom physicalSecondLaw : True\n",
    );
    put(&root, "vendored/Copy.lean", "axiom physicalSecondLaw : True\n");
    put(
        &root,
        "other/Carrier.lean",
        "axiom carrier_a : Type\naxiom carrier_b : Type\n/- axiom in_comment : Type -/\n",
    );
    put(&root, "target/skipped.lean", "axiom skipped : True\n");
    let oracle_script = workspace().join("workspace/scripts/check_axiom_floor.py");
    let script = oracle_script.to_str().expect("utf8");
    // the root is given as "." from inside the fixture: the oracle skips a directory whose spelled path contains a
    // skip word, so an absolute fixture path under a build root would be skipped whole
    for allow in [false, true] {
        let mut args_py = vec![script, "--root", "."];
        let mut args_rs = vec!["axiom-floor", "--root", "."];
        if allow {
            args_py.push("--allow-vendored");
            args_rs.push("--allow-vendored");
        }
        let oracle = python(&root, &args_py);
        let ours = rust(&root, &args_rs);
        assert_eq!(
            (ours.code, with_pass_line_cut(&ours.stdout)),
            (
                oracle.code,
                with_pass_line_cut(&without_private_precedent(&oracle.stdout))
            ),
            "allow_vendored={allow}"
        );
        assert_eq!(ours.code, 1, "the non-physical axioms breach the floor");
        assert!(
            ours.stdout.contains("carrier_a, carrier_b") && !ours.stdout.contains("skipped"),
            "{}",
            ours.stdout
        );
    }
    // a tree whose only breach is a vendored copy of the physical axiom
    let vendored = fixture("floor-vendored");
    put(
        &vendored,
        "umst/umst-formal/Lean/LandauerLaw.lean",
        "axiom physicalSecondLaw : True\n",
    );
    put(&vendored, "vendored/Copy.lean", "axiom physicalSecondLaw : True\n");
    for (allow, want) in [(false, 1), (true, 0)] {
        let flag: &[&str] = if allow { &["--allow-vendored"] } else { &[] };
        let oracle = python(&vendored, &[&[script, "--root", "."], flag].concat());
        let ours = rust(&vendored, &[&["axiom-floor", "--root", "."], flag].concat());
        assert_eq!(
            (ours.code, with_pass_line_cut(&ours.stdout)),
            (
                oracle.code,
                with_pass_line_cut(&without_private_precedent(&oracle.stdout))
            ),
            "allow_vendored={allow}"
        );
        assert_eq!(ours.code, want, "{}", ours.stdout);
    }
    python(&root, &[script, "--root", ".", "--json", "py.json"]);
    rust(&root, &["axiom-floor", "--root", ".", "--json", "rs.json"]);
    assert_eq!(
        std::fs::read_to_string(root.join("rs.json")).expect("rs"),
        std::fs::read_to_string(root.join("py.json")).expect("py")
    );
}

// ---- the witness grid, anchors and workflow extracts ------------------------------------------------------------

#[test]
fn the_witness_grid_is_the_frozen_scripts_output_byte_for_byte() {
    let formal = workspace().join("umst/umst-formal");
    let oracle = python(&formal, &["scripts/export_coordination_cost_witness_grid.py"]);
    let ours = rust(&formal, &["witness-grid"]);
    assert_eq!((ours.code, &ours.stdout), (oracle.code, &oracle.stdout));
    let doc: Value = serde_json::from_str(&ours.stdout).expect("json");
    assert_eq!(doc["rows"].as_array().map(Vec::len), Some(10));
    // the exact rational is k_B of the 2019 SI; the row for 4 bits at 300 K is k_B T ln 2 I
    assert_eq!(doc["si_constants"]["k_boltzmann_si_float"], json!(1.380649e-23));
    let dir = fixture("grid");
    let target = dir.join("nested/grid.json");
    let written = rust(&dir, &["witness-grid", "--write", "nested/grid.json"]);
    let oracle_written = python(
        &formal,
        &[
            "scripts/export_coordination_cost_witness_grid.py",
            "--write",
            dir.join("py/grid.json").to_str().expect("utf8"),
        ],
    );
    assert_eq!(oracle_written.code, 0);
    assert_eq!(written.code, 0);
    assert!(written.stdout.contains("(10 rows)"));
    assert_eq!(
        std::fs::read_to_string(target).expect("rs"),
        std::fs::read_to_string(dir.join("py/grid.json")).expect("py")
    );
}

#[test]
fn json_text_equals_the_python_dumps_of_the_same_values() {
    let probe = "import json;print(json.dumps({'f':[0.0,1.0,0.5,1e16,1e15,1e-5,0.0001,123456.789,-2.5,1.2428e-21,100.0],'s':'a\"b\\\\c\\n é ≠ \\u0001','e':[],'o':{},'n':{'k':[1,{'z':True}]}},indent=2))";
    let oracle = python(&workspace(), &["-c", probe]);
    let doc = Json::obj([
        (
            "f",
            Json::Arr(
                [
                    0.0, 1.0, 0.5, 1e16, 1e15, 1e-5, 0.0001, 123456.789, -2.5, 1.2428e-21, 100.0,
                ]
                .into_iter()
                .map(Json::Float)
                .collect(),
            ),
        ),
        ("s", Json::str("a\"b\\c\n é ≠ \u{1}")),
        ("e", Json::Arr(vec![])),
        ("o", Json::Obj(vec![])),
        (
            "n",
            Json::obj([("k", Json::Arr(vec![Json::Int(1), Json::obj([("z", Json::Bool(true))])]))]),
        ),
    ]);
    assert_eq!(format!("{}\n", doc.render(2).expect("render")), oracle.stdout);
    assert!(Json::Float(f64::NAN).render(2).is_err(), "NaN has no JSON text");
}

#[test]
fn anchors_resolve_as_the_frozen_script_resolves_them_on_a_planted_workspace() {
    let ws = fixture("anchors");
    put(
        &ws,
        "workspace/scripts/check_formal_anchor_resolve.py",
        &std::fs::read_to_string(workspace().join("workspace/scripts/check_formal_anchor_resolve.py")).expect("oracle"),
    );
    let src = "umst-concrete-cartridge/crates/umst-concrete-cartridge/src";
    put(
        &ws.join("workspace"),
        &format!("{src}/lib.rs"),
        "/// formal_anchor: lean://umst-formal/Lean/Present.lean#present_decl\n/// formal_status: Mechanised\npub fn a() {}\n\
         /// formal_anchor: lean://umst-formal/Lean/Present.lean#unindexed_decl\n/// formal_status: Mechanised\npub fn b() {}\n\
         /// formal_anchor: lean://umst-formal/Lean/Gone.lean#gone_decl\n/// formal_status: Mechanised\npub fn c() {}\n\
         /// formal_anchor: lean://umst-formal/Lean/Draft.lean#draft_decl\n/// formal_status: Draft\npub fn d() {}\n",
    );
    put(
        &ws.join("workspace"),
        "umst-formal/artifacts/catalog.json",
        r#"{"modules": [{"path": "Lean/Present.lean", "module": "Present", "declarations": {"theorems": ["present_decl"]}}]}"#,
    );
    put(
        &ws.join("workspace"),
        "umst-concrete-cartridge/calibration/profile.toml",
        "anchor = \"lean://umst-formal-double-slit/Lean/Other.lean#other_decl\"\n",
    );
    let oracle = python(&ws, &["workspace/scripts/check_formal_anchor_resolve.py"]);
    let ours = rust(
        &ws,
        &[
            "anchor-resolve",
            "--workspace",
            ws.join("workspace").to_str().expect("utf8"),
        ],
    );
    assert_eq!(oracle.code, 1);
    assert_eq!(
        (ours.code, fail_lines(&ours.stderr)),
        (oracle.code, fail_lines(&oracle.stderr))
    );
    let warns = |s: &str| {
        s.lines()
            .filter(|l| l.starts_with("WARN"))
            .map(str::to_string)
            .collect::<Vec<_>>()
    };
    assert_eq!(warns(&ours.stderr), warns(&oracle.stderr));
    assert!(
        ours.stderr.contains("module Gone.lean not in umst-formal catalog")
            && ours.stderr.contains("catalog missing for repo umst-formal-double-slit")
    );
    // a workspace whose anchors all resolve prints the oracle's OK line
    put(&ws.join("workspace"), &format!("{src}/lib.rs"), "/// formal_anchor: lean://umst-formal/Lean/Present.lean#present_decl\n/// formal_status: Mechanised\npub fn a() {}\n");
    put(
        &ws.join("workspace"),
        "umst-concrete-cartridge/calibration/profile.toml",
        "# a profile with no anchors\n",
    );
    let (oracle, ours) = (
        python(&ws, &["workspace/scripts/check_formal_anchor_resolve.py"]),
        rust(
            &ws,
            &[
                "anchor-resolve",
                "--workspace",
                ws.join("workspace").to_str().expect("utf8"),
            ],
        ),
    );
    assert_eq!((ours.code, &ours.stdout), (oracle.code, &oracle.stdout));
    assert_eq!(
        ours.stdout,
        "check_formal_anchor_resolve: OK (1 mechanised lean:// anchors)\n"
    );
    // a workspace without the cartridge skips, as the oracle does
    let bare = fixture("anchors-bare");
    let ours = rust(&bare, &["anchor-resolve", "--workspace", bare.to_str().expect("utf8")]);
    assert_eq!(
        (ours.code, ours.stderr.as_str()),
        (0, "SKIP: umst-concrete-cartridge src not present\n")
    );
}

/// The two inline extracts of workspace/bin/formal_preflight.sh, verbatim, as the oracle.
const CARGO_STEPS_ORACLE: &str = r#"
import glob, re
seen = set()
for wf in sorted(glob.glob(".github/workflows/*.yml")):
    wd = None
    for line in open(wf, encoding="utf-8"):
        m = re.match(r"\s*-?\s*working-directory:\s*(\S+)", line)
        if m:
            wd = m.group(1)
            continue
        m = re.match(r"\s*-?\s*run:\s*(cargo\s.*\S)\s*$", line)
        if m and wd and (wd, m.group(1)) not in seen:
            seen.add((wd, m.group(1)))
            print(f"{wd}\t{m.group(1)}")
        if re.match(r"\s*-\s*(name|uses):", line):
            wd = None
"#;

const DOCS_LINT_ORACLE: &str = r#"
import glob, re
for wf in sorted(glob.glob(".github/workflows/*.yml")):
    lines = open(wf, encoding="utf-8").read().splitlines()
    i = 0
    while i < len(lines):
        m = re.match(r"^(\s*)-?\s*run:\s*(.*)$", lines[i])
        if not m:
            i += 1
            continue
        indent, head = len(m.group(1)), m.group(2).strip()
        if head in ("|", ">", "|-", ">-"):
            body, i = [], i + 1
            while i < len(lines) and (not lines[i].strip() or len(lines[i]) - len(lines[i].lstrip()) > indent):
                body.append(lines[i].strip())
                i += 1
            script = "\n".join(b for b in body if b)
        else:
            script, i = head, i + 1
        if script.split() and script.split()[0] == "markdownlint":
            print(script.replace("\\\n", " ").replace("\n", " "))
"#;

#[test]
fn the_workflow_extracts_equal_the_inline_scripts_on_the_live_and_a_planted_workflow() {
    let formal = workspace().join("umst/umst-formal");
    let planted = fixture("workflow");
    put(
        &planted,
        ".github/workflows/a.yml",
        "jobs:\n  x:\n    steps:\n      - name: one\n        working-directory: ffi-bridge\n        run: cargo test --lib\n      - name: two\n        run: cargo build\n      - name: three\n        working-directory: ffi-bridge\n        run: cargo test --lib\n      - name: lint\n        run: |\n          markdownlint README.md \\\n            Docs/A.md --config .markdownlint.json\n\n          echo done\n      - name: single\n        run: markdownlint X.md\n",
    );
    put(
        &planted,
        ".github/workflows/b.yml",
        "steps:\n  - uses: actions/checkout\n  - working-directory: other\n    run: cargo fmt --check\n",
    );
    for dir in [formal, planted] {
        let oracle = python(&dir, &["-c", CARGO_STEPS_ORACLE]);
        let ours = rust(&dir, &["cargo-steps"]);
        assert_eq!(
            (ours.code, &ours.stdout),
            (oracle.code, &oracle.stdout),
            "cargo-steps in {}",
            dir.display()
        );
        let oracle = python(&dir, &["-c", DOCS_LINT_ORACLE]);
        let ours = rust(&dir, &["docs-lint-steps"]);
        assert_eq!(
            (ours.code, &ours.stdout),
            (oracle.code, &oracle.stdout),
            "docs-lint-steps in {}",
            dir.display()
        );
    }
    let texts =
        vec![std::fs::read_to_string(workspace().join("umst/umst-formal/.github/workflows/ci.yml")).expect("ci.yml")];
    assert!(!cargo_steps(&texts).is_empty() && !docs_lint_steps(&texts).is_empty());
    assert!(cargo_steps(&[]).is_empty() && docs_lint_steps(&[]).is_empty());
}

// ---- the migration -----------------------------------------------------------------------------------------------

#[test]
fn the_repository_runs_the_rust_bin_and_the_frozen_scripts_name_their_successor() {
    let ws = workspace();
    let read = |rel: &str| std::fs::read_to_string(ws.join(rel)).unwrap_or_else(|e| panic!("{rel}: {e}"));
    let manifest = read("umst/umst-formal/Cargo.toml");
    assert!(manifest.contains("\"tools/formal-parity\""), "the workspace member");
    let ci = read("umst/umst-formal/.github/workflows/ci.yml");
    assert!(
        !ci.contains("python3 scripts/check_formal_parity.py") && !ci.contains("python3 scripts/check_lean_axioms.py"),
        "CI starts no python for the gates the bin replaces"
    );
    assert!(
        ci.contains("-p formal-parity -- --summary") && ci.contains("-p formal-parity -- lean-axioms"),
        "CI runs the Rust bin"
    );
    for rel in [
        "scripts/check_formal_anchor_resolve.py",
        "workspace/scripts/check_formal_anchor_resolve.py",
        "workspace/scripts/check_axiom_floor.py",
    ] {
        assert!(
            read(rel).contains(
                "Superseded by formal-parity (FORMAL-PARITY-CHECK-IN-RUST, tools/formal-parity in umst-formal)"
            ),
            "{rel}"
        );
    }
    for rel in [
        "umst/umst-formal/scripts/check_formal_parity.py",
        "umst/umst-formal/scripts/check_lean_axioms.py",
        "umst/umst-formal/scripts/export_coordination_cost_witness_grid.py",
    ] {
        assert!(
            read(rel).contains("Superseded by formal-parity (FORMAL-PARITY-CHECK-IN-RUST)"),
            "{rel}"
        );
    }
    let shell = read("umst/umst-formal/scripts/verify_science_cartridge.sh");
    for replaced in [
        "check_lean_axioms.py",
        "check_formal_anchor_resolve.py",
        "check_formal_parity.py",
    ] {
        assert!(
            !shell.contains(replaced),
            "the shell caller still runs the replaced script {replaced}"
        );
    }
    assert!(shell.contains("-p formal-parity -- lean-axioms") && shell.contains("-p formal-parity -- anchor-resolve"));
}
