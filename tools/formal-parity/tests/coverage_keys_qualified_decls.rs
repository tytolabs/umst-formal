// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0

//! Tests for `FORMAL-PARITY-COVERAGE-KEYS-QUALIFIED-DECLS`:
//! 1. A Lean file declaring `Evidence.le` and `Outcome.le` produces two distinct
//!    `DebtKey` entries rather than collapsing both into `"le"`.
//! 2. Adding `Outcome.le` when only `Evidence.le` (or legacy `"le"`) is in base
//!    debt refuses with `LeanOnlyAdded` unless twinned or explicitly re-baselined.
//! 3. Two declarations in distinct namespaces (`namespace A / def p` and
//!    `namespace B / def p`) match their respective qualified `formal_parity.json`
//!    rows independently.

use formal_parity::coverage::{
    coverage, lean_declarations, CoverageFault, CoverageInput, DebtKey, DeclKind,
};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};

#[test]
fn dotted_decls_with_same_short_name_produce_distinct_debt_keys() {
    let src = r#"
structure Evidence where
  ok : Bool

def Evidence.le (e f : Evidence) : Prop :=
  e.ok = true -> f.ok = true

structure Outcome where
  rank : Nat

def Outcome.le (a b : Outcome) : Prop :=
  a.rank <= b.rank
"#;
    let decls = lean_declarations("Lean/LearningLoopLaws.lean", src).expect("scan succeeds");
    let keys: BTreeSet<DebtKey> = decls.iter().map(|d| d.key()).collect();
    assert_eq!(
        keys.len(),
        2,
        "Evidence.le and Outcome.le must not collapse onto a single DebtKey: {keys:?}"
    );
    assert!(keys.contains(&DebtKey {
        file: "Lean/LearningLoopLaws.lean".to_string(),
        name: "Evidence.le".to_string(),
        kind: DeclKind::DefProp,
    }));
    assert!(keys.contains(&DebtKey {
        file: "Lean/LearningLoopLaws.lean".to_string(),
        name: "Outcome.le".to_string(),
        kind: DeclKind::DefProp,
    }));
}

#[test]
fn adding_second_colliding_decl_refuses_with_lean_only_added_even_against_legacy_debt() {
    let src = r#"
def Evidence.le (a b : Nat) : Prop := a <= b
def Outcome.le (a b : Nat) : Prop := a <= b
"#;
    let decls = lean_declarations("Lean/LearningLoopLaws.lean", src).expect("scan succeeds");
    let empty_doc = json!({
        "schema": "umst_formal_parity_v1",
        "contract_modules": [],
        "max_absent": 0,
        "statements": []
    });
    let no_read = |_: &str| Err("absent".to_string());

    // Case 2a: only qualified `Evidence.le` is in debt -> `Outcome.le` must refuse LeanOnlyAdded.
    let mut qualified_debt = BTreeSet::new();
    qualified_debt.insert(DebtKey {
        file: "Lean/LearningLoopLaws.lean".to_string(),
        name: "Evidence.le".to_string(),
        kind: DeclKind::DefProp,
    });
    let rep_q = coverage(&CoverageInput {
        decls: &decls,
        doc: &empty_doc,
        debt: Some(&qualified_debt),
        base_debt: Some(&qualified_debt),
        rebaselines: &[],
        base_rebaselines: &[],
        diff: None,
        research: &[],
        require_clean: None,
        absent_cells: None,
        read: &no_read,
    })
    .expect("coverage runs");
    assert!(
        rep_q.faults.contains(&CoverageFault::LeanOnlyAdded {
            file: "Lean/LearningLoopLaws.lean".to_string(),
            name: "Outcome.le".to_string(),
            kind: DeclKind::DefProp,
        }),
        "Outcome.le must refuse LeanOnlyAdded when only Evidence.le is in debt: {:?}",
        rep_q.faults
    );

    // Case 2b: legacy single bare `"le"` entry in debt covers at most ONE declaration, so the
    // second colliding declaration (`Outcome.le`) still refuses LeanOnlyAdded.
    let mut legacy_debt = BTreeSet::new();
    legacy_debt.insert(DebtKey {
        file: "Lean/LearningLoopLaws.lean".to_string(),
        name: "le".to_string(),
        kind: DeclKind::DefProp,
    });
    let rep_legacy = coverage(&CoverageInput {
        decls: &decls,
        doc: &empty_doc,
        debt: Some(&legacy_debt),
        base_debt: Some(&legacy_debt),
        rebaselines: &[],
        base_rebaselines: &[],
        diff: None,
        research: &[],
        require_clean: None,
        absent_cells: None,
        read: &no_read,
    })
    .expect("coverage runs");
    assert!(
        rep_legacy.faults.contains(&CoverageFault::LeanOnlyAdded {
            file: "Lean/LearningLoopLaws.lean".to_string(),
            name: "Outcome.le".to_string(),
            kind: DeclKind::DefProp,
        }),
        "legacy bare `le` debt entry must cover at most one declaration, refusing Outcome.le: {:?}",
        rep_legacy.faults
    );
}

#[test]
fn distinct_namespaces_with_same_short_name_match_qualified_parity_rows_independently() {
    let lean_src = r#"
namespace A
def p : Prop := True
end A

namespace B
def p : Prop := True
end B
"#;
    let decls = lean_declarations("Lean/Namespaced.lean", lean_src).expect("scan succeeds");
    let names: Vec<&str> = decls.iter().map(|d| d.name.as_str()).collect();
    assert_eq!(names, vec!["A.p", "B.p"]);

    let doc = json!({
        "schema": "umst_formal_parity_v1",
        "contract_modules": [],
        "max_absent": 0,
        "statements": [
            {
                "id": "ns.a_p",
                "statement": "A.p holds",
                "lean": {"name": "A.p", "file": "Lean/Namespaced.lean"},
                "coq": {"name": "a_p", "file": "Coq/Namespaced.v"},
                "agda": {"name": "a-p", "file": "Agda/Namespaced.agda"},
                "haskell": {"name": "a_p", "file": "Haskell/Namespaced.hs"}
            },
            {
                "id": "ns.b_p",
                "statement": "B.p holds",
                "lean": {"name": "B.p", "file": "Lean/Namespaced.lean"},
                "coq": {"name": "b_p", "file": "Coq/Namespaced.v"},
                "agda": {"name": "b-p", "file": "Agda/Namespaced.agda"},
                "haskell": {"name": "b_p", "file": "Haskell/Namespaced.hs"}
            }
        ]
    });

    // Coq declares `a_p` as a complete proof, while `b_p` is omitted -> ONLY `B.p` fails TwinMissing,
    // proving `A.p` and `B.p` resolved to their respective qualified rows independently.
    let mut files: BTreeMap<&str, &str> = BTreeMap::new();
    files.insert("Coq/Namespaced.v", "Definition a_p : Prop := True.\n");
    files.insert("Agda/Namespaced.agda", "a-p : Set\na-p = Set\nb-p : Set\nb-p = Set\n");
    files.insert("Haskell/Namespaced.hs", "a_p :: ()\na_p = ()\nb_p :: ()\nb_p = ()\n");

    let empty_debt = BTreeSet::new();
    let reader = |rel: &str| {
        files
            .get(rel)
            .map(|s| (*s).to_string())
            .ok_or_else(|| format!("missing {rel}"))
    };
    let rep = coverage(&CoverageInput {
        decls: &decls,
        doc: &doc,
        debt: Some(&empty_debt),
        base_debt: Some(&empty_debt),
        rebaselines: &[],
        base_rebaselines: &[],
        diff: None,
        research: &[],
        require_clean: None,
        absent_cells: None,
        read: &reader,
    })
    .expect("coverage runs");

    assert!(
        rep.faults.contains(&CoverageFault::TwinMissing {
            file: "Lean/Namespaced.lean".to_string(),
            name: "B.p".to_string(),
            language: "coq",
        }),
        "B.p must fail Coq TwinMissing independently of A.p: {:?}",
        rep.faults
    );
    assert!(
        !rep.faults.iter().any(|f| matches!(
            f,
            CoverageFault::TwinMissing { name, language: "coq", .. } if name == "A.p"
        )),
        "A.p must NOT fail Coq TwinMissing when its own Coq twin a_p is present: {:?}",
        rep.faults
    );
}

#[test]
fn live_learning_loop_laws_has_zero_coverage_faults() {
    let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("tools dir")
        .parent()
        .expect("repo root");
    let lean_text = std::fs::read_to_string(repo_root.join("Lean/LearningLoopLaws.lean"))
        .expect("read Lean/LearningLoopLaws.lean");
    let decls = lean_declarations("Lean/LearningLoopLaws.lean", &lean_text)
        .expect("scan LearningLoopLaws.lean");
    let keys: BTreeSet<DebtKey> = decls.iter().map(|d| d.key()).collect();
    assert!(keys.contains(&DebtKey {
        file: "Lean/LearningLoopLaws.lean".to_string(),
        name: "UMST.LearningLoop.Evidence.le".to_string(),
        kind: DeclKind::DefProp,
    }));
    assert!(keys.contains(&DebtKey {
        file: "Lean/LearningLoopLaws.lean".to_string(),
        name: "UMST.LearningLoop.Outcome.le".to_string(),
        kind: DeclKind::DefProp,
    }));

    let doc: serde_json::Value = serde_json::from_str(
        &std::fs::read_to_string(repo_root.join("formal_parity.json")).expect("read parity"),
    )
    .expect("parse formal_parity.json");
    let debt_val: serde_json::Value = serde_json::from_str(
        &std::fs::read_to_string(repo_root.join("lean_only_debt.json")).expect("read debt"),
    )
    .expect("parse lean_only_debt.json");
    let debt = formal_parity::coverage::parse_debt(&debt_val).expect("parse debt entries");
    let reader = |rel: &str| std::fs::read_to_string(repo_root.join(rel)).map_err(|e| e.to_string());
    let rep = coverage(&CoverageInput {
        decls: &decls,
        doc: &doc,
        debt: Some(&debt),
        base_debt: Some(&debt),
        rebaselines: &[],
        base_rebaselines: &[],
        diff: None,
        research: &[],
        require_clean: None,
        absent_cells: None,
        read: &reader,
    })
    .expect("coverage runs on live LearningLoopLaws.lean");
    assert!(
        rep.faults.is_empty(),
        "live Lean/LearningLoopLaws.lean must have zero coverage faults: {:?}",
        rep.faults
    );
}
