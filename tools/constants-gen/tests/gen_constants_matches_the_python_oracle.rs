// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! The Rust constants generator against the frozen Python oracle `scripts/gen_constants.py`: on the committed table
//! the rendering equals every committed generated file byte for byte, on mutated tables it equals what the oracle
//! writes, and a malformed table or bound is refused by name.

use constants_gen::{
    admitted, big, declare_evidence_module, f64_text, generate, generate_oracle_layer, integers,
    interval, outputs, readme_update, rounded_into, scientific, selftest, to_f64, wrap, Bound,
    BoundRefusal, Endpoint, Generated, Inputs, Parity, ReadmeState, Refusal, Repo, Table, Q,
    SIBLING_SUPERSEDED_ORACLE_PATHS,
};
use num_bigint::BigInt;
use serde_json::{json, Value};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

fn root() -> PathBuf {
    match std::env::var("UMST_FORMAL_ROOT") {
        Ok(r) => PathBuf::from(r),
        Err(_) => Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."),
    }
}

/// The README the frozen oracle writes for a README of the Rust generator: the one departure of the Rust template is
/// that a second-law item opens with its symbol in a code span (CONSTANTS-README-BLOCK-PASSES-GDK), so the span is
/// removed from the items that follow the second-law heading and the texts then compare byte for byte.
fn in_oracle_form(readme: &str) -> String {
    let mut in_list = false;
    let mut out = Vec::new();
    for line in readme.split('\n') {
        if line == "Where these constants enter the second law:" {
            in_list = true;
        } else if in_list && !line.is_empty() && !line.starts_with("- ") {
            in_list = false;
        }
        let item = line
            .strip_prefix("- `")
            .and_then(|rest| rest.split_once("`: "))
            .filter(|_| in_list);
        out.push(match item {
            Some((symbol, rest)) => format!("- {symbol}: {rest}"),
            None => line.to_string(),
        });
    }
    out.join("\n")
}

fn read(root: &Path, rel: &str) -> Option<String> {
    std::fs::read_to_string(root.join(rel)).ok()
}

struct Tree {
    constants: String,
    parity: Option<String>,
    lakefile: Option<String>,
    readme: Option<String>,
}

impl Tree {
    fn read(root: &Path) -> Tree {
        Tree {
            constants: read(root, "constants/constants.json")
                .expect("constants/constants.json is committed"),
            parity: read(root, "formal_parity.json"),
            lakefile: read(root, "Lean/lakefile.lean"),
            readme: read(root, "README.md"),
        }
    }
    fn inputs(&self) -> Inputs<'_> {
        Inputs {
            constants_json: &self.constants,
            parity_json: self.parity.as_deref(),
            lakefile: self
                .lakefile
                .as_deref()
                .expect("Lean/lakefile.lean is committed"),
            readme: self.readme.as_deref(),
        }
    }
    /// Everything the generator emits, the evidence sum included.
    fn generate(&self) -> Result<Generated, Vec<Refusal>> {
        generate(&self.inputs())
    }
    /// What the frozen Python generator writes.
    fn generate_oracle(&self) -> Result<Generated, Vec<Refusal>> {
        generate_oracle_layer(&self.inputs())
    }
}

fn scratch(name: &str) -> PathBuf {
    static N: AtomicUsize = AtomicUsize::new(0);
    let p = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!(
        "{name}-{}-{}",
        std::process::id(),
        N.fetch_add(1, Ordering::SeqCst)
    ));
    std::fs::create_dir_all(&p).expect("scratch dir");
    p
}

fn put(root: &Path, rel: &str, text: &str) {
    let full = root.join(rel);
    std::fs::create_dir_all(full.parent().expect("parent")).expect("mkdir");
    std::fs::write(full, text).expect("write");
}

fn python(args: &[&str], cwd: &Path) -> std::process::Output {
    Command::new("python3")
        .args(args)
        .current_dir(cwd)
        .output()
        .expect("python3 runs the frozen oracle")
}

// ------------------------------------------------------------------------------------------------- the committed files

#[test]
fn rendering_equals_every_committed_file_byte_for_byte() {
    let root = root();
    let g = Tree::read(&root)
        .generate_oracle()
        .expect("the committed table generates");
    assert!(
        g.files.len() >= 4,
        "a non-degenerate output: {} files",
        g.files.len()
    );
    for (path, text) in &g.files {
        let committed = read(&root, path).unwrap_or_else(|| panic!("{path} is committed"));
        assert!(!text.is_empty(), "{path} is not empty");
        // the differences the Rust-only layers make to the oracle's files: the crate root declares the evidence
        // module and, when the table holds integer rows, declares pq_arith and ends with the integers block
        let declared = (path == "constants-rs/src/lib.rs")
            .then(|| declare_evidence_module(text).expect("the crate root has inner attributes"));
        let without_integers = match committed.split_once(integers::RUST_BLOCK_START) {
            Some((head, _)) => head.replacen(integers::PQ_ARITH_DECLARATION, "", 1),
            None => committed.clone(),
        };
        assert!(
            &committed == text || declared.as_ref() == Some(&without_integers),
            "{path} differs from the Rust rendering"
        );
    }
    assert_eq!(
        g.readme,
        ReadmeState::Current,
        "the README block is the Rust rendering"
    );
}

#[test]
fn frozen_oracle_admits_the_same_files() {
    let root = root();
    let tree = Tree::read(&root);
    let g = tree.generate_oracle().expect("generates");
    // a tree holding exactly the Rust rendering of the oracle layer, with the oracle beside it
    let dir = scratch("oracle-admits");
    put(
        &dir,
        "scripts/gen_constants.py",
        &read(&root, "scripts/gen_constants.py").expect("oracle"),
    );
    put(&dir, "constants/constants.json", &tree.constants);
    for (rel, text) in [
        ("formal_parity.json", &tree.parity),
        ("Lean/lakefile.lean", &tree.lakefile),
    ] {
        put(&dir, rel, text.as_deref().expect("input committed"));
    }
    put(
        &dir,
        "README.md",
        &match &g.readme {
            ReadmeState::Updated(md) => in_oracle_form(md),
            _ => in_oracle_form(&tree.readme.clone().expect("README committed")),
        },
    );
    for (path, text) in &g.files {
        put(&dir, path, text);
    }
    let out = python(&["scripts/gen_constants.py", "--check"], &dir);
    assert!(
        out.status.success(),
        "the oracle refuses the Rust rendering: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

/// Copy the oracle and its inputs into a scratch tree, apply `mutate` to the table, run the oracle in write mode and
/// compare every file it wrote with the Rust rendering of the same table.
fn differential(name: &str, mutate: impl Fn(&mut Value)) {
    let root = root();
    let tree = Tree::read(&root);
    let mut table: Value = serde_json::from_str(&tree.constants).expect("table is JSON");
    mutate(&mut table);
    let mutated = serde_json::to_string_pretty(&table).expect("serialises");
    let dir = scratch(name);
    put(&dir, "constants/constants.json", &mutated);
    put(
        &dir,
        "scripts/gen_constants.py",
        &read(&root, "scripts/gen_constants.py").expect("oracle"),
    );
    for (rel, text) in [
        ("formal_parity.json", &tree.parity),
        ("Lean/lakefile.lean", &tree.lakefile),
        ("README.md", &tree.readme),
    ] {
        let text = text.as_deref().expect("input committed");
        put(
            &dir,
            rel,
            &if rel == "README.md" {
                in_oracle_form(text)
            } else {
                text.to_string()
            },
        );
    }
    let out = python(&["scripts/gen_constants.py", "--write"], &dir);
    assert!(
        out.status.success(),
        "{name}: the oracle refuses the mutated table: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let tree_readme = tree.readme.clone().expect("README committed");
    let rust = Tree {
        constants: mutated,
        ..tree
    }
    .generate_oracle()
    .unwrap_or_else(|e| panic!("{name}: Rust refuses: {e:?}"));
    let mut compared = 0;
    for (path, text) in &rust.files {
        let py = read(&dir, path).unwrap_or_else(|| panic!("{name}: the oracle wrote no {path}"));
        assert_eq!(&py, text, "{name}: {path} differs from the oracle");
        compared += 1;
    }
    assert!(compared >= 4, "{name}: {compared} files compared");
    let expected_readme = match rust.readme {
        ReadmeState::Updated(md) => md,
        ReadmeState::Current => tree_readme,
        ReadmeState::NoBlock => panic!("{name}: the committed README holds the constants block"),
    };
    assert_eq!(
        read(&dir, "README.md").expect("readme"),
        in_oracle_form(&expected_readme),
        "{name}: README differs from the oracle"
    );
}

fn rows_of(t: &mut Value) -> &mut Vec<Value> {
    t["constants"].as_array_mut().expect("constants")
}

fn cited_positive_ids(t: &Value) -> Vec<String> {
    let in_bound: Vec<&str> = t["bounds"]
        .as_array()
        .expect("bounds")
        .iter()
        .filter_map(|b| b["row"].as_str())
        .collect();
    t["constants"]
        .as_array()
        .expect("constants")
        .iter()
        .filter(|r| {
            r["status"] == "cited"
                && r.get("uncertainty_num").is_none()
                && r["den"] == "1"
                && r["num"]
                    .as_str()
                    .is_some_and(|n| n.chars().all(|c| c.is_ascii_digit()))
        })
        .filter(|r| !in_bound.contains(&r["id"].as_str().unwrap_or("")))
        .map(|r| r["id"].as_str().expect("id").to_string())
        .collect()
}

#[test]
fn a_changed_cited_value_renders_as_the_oracle_does() {
    differential("changed-value", |t| {
        let id = cited_positive_ids(t).remove(0);
        let r = rows_of(t)
            .iter_mut()
            .find(|r| r["id"] == id.as_str())
            .expect("row");
        r["num"] = json!("7");
    });
}

#[test]
fn a_flipped_bound_strictness_renders_as_the_oracle_does() {
    differential("flipped-strictness", |t| {
        let b = t["bounds"]
            .as_array_mut()
            .expect("bounds")
            .iter_mut()
            .find(|b| b["row"].is_null() && !b["lower"].is_null())
            .expect("bound");
        let s = b["lower"]["strict"].as_bool().expect("strict");
        b["lower"]["strict"] = json!(!s);
    });
}

#[test]
fn a_changed_measured_uncertainty_renders_as_the_oracle_does() {
    differential("changed-uncertainty", |t| {
        let r = rows_of(t)
            .iter_mut()
            .find(|r| r["status"] == "measured")
            .expect("a measured row");
        r["uncertainty_num"] = json!("999");
    });
}

#[test]
fn a_new_derived_quotient_renders_as_the_oracle_does() {
    differential("new-derived", |t| {
        let ids = cited_positive_ids(t);
        let formula = format!("{} / ({} * 2)", ids[0], ids[1]);
        rows_of(t).push(json!({"id": "quotientOfCited", "symbol": "Q", "name": "a quotient of two cited rows", "unit": "1",
            "status": "derived", "formula": formula, "fibre": "both"}));
    });
}

#[test]
fn a_linear_derived_row_with_a_negative_value_renders_as_the_oracle_does() {
    differential("new-linear", |t| {
        let ids = cited_positive_ids(t);
        let formula = format!("{} - {} - 3", ids[0], ids[1]);
        rows_of(t).push(json!({"id": "differenceOfCited", "symbol": "D", "name": "a difference of two cited rows", "unit": "1",
            "status": "derived", "formula": formula, "fibre": "acting"}));
    });
}

// ------------------------------------------------------------------------------------------------- refusals

fn table_json(extra_rows: Vec<Value>, bounds: Vec<Value>) -> String {
    let mut rows = vec![
        json!({"id": "c", "symbol": "c", "name": "c", "unit": "m s⁻¹", "status": "cited", "authority": "A",
        "num": "3", "den": "1", "fibre": "both"}),
    ];
    rows.extend(extra_rows);
    json!({"authorities": {"A": "A source: Table 1"}, "constants": rows, "bounds": bounds})
        .to_string()
}

#[test]
fn a_row_with_no_unit_is_refused_by_name() {
    let mut row = json!({"id": "noUnitRow", "symbol": "n", "name": "n", "status": "cited", "authority": "A", "num": "1", "den": "1", "fibre": "both"});
    row.as_object_mut().expect("object").remove("unit");
    let err =
        Table::parse(&table_json(vec![row], vec![])).expect_err("a row with no unit is refused");
    assert!(
        err.contains(&Refusal::MissingField {
            owner: "noUnitRow".into(),
            field: "unit".into()
        }),
        "{err:?}"
    );
    assert!(err.iter().any(|e| e.to_string().contains("noUnitRow")));
}

#[test]
fn malformed_rows_are_refused_with_their_own_case() {
    type Case = (&'static str, Value, fn(&Refusal) -> bool);
    let cases: Vec<Case> = vec![
        (
            "zero denominator",
            json!({"id": "z", "num": "1", "den": "0"}),
            |r| matches!(r, Refusal::ZeroDenominator { owner } if owner == "z"),
        ),
        (
            "bad integer",
            json!({"id": "z", "num": "1.5", "den": "1"}),
            |r| matches!(r, Refusal::BadInteger { owner, .. } if owner == "z"),
        ),
        (
            "huge exponent",
            json!({"id": "z", "num": "10^9999999", "den": "1"}),
            |r| matches!(r, Refusal::ExponentTooLarge { owner, .. } if owner == "z"),
        ),
        (
            "unknown fibre",
            json!({"id": "z", "fibre": "sideways"}),
            |r| matches!(r, Refusal::UnknownFibre { row, .. } if row == "z"),
        ),
        (
            "unknown status",
            json!({"id": "z", "status": "guessed"}),
            |r| matches!(r, Refusal::UnknownStatus { row, .. } if row == "z"),
        ),
        (
            "unknown authority",
            json!({"id": "z", "authority": "Nowhere"}),
            |r| matches!(r, Refusal::UnknownAuthority { row, .. } if row == "z"),
        ),
        (
            "half uncertainty",
            json!({"id": "z", "uncertainty_num": "1"}),
            |r| matches!(r, Refusal::UncertaintyHalfStated { row } if row == "z"),
        ),
        (
            "both stated and absent",
            json!({"id": "z", "uncertainty_num": "1", "uncertainty_den": "2", "uncertainty_absent": "later"}),
            |r| matches!(r, Refusal::UncertaintyBothStatedAndAbsent { row } if row == "z"),
        ),
        (
            "measured without uncertainty",
            json!({"id": "z", "status": "measured"}),
            |r| matches!(r, Refusal::MeasuredWithoutUncertainty { row } if row == "z"),
        ),
        (
            "forward reference",
            json!({"id": "z", "status": "derived", "formula": "later * 2"}),
            |r| matches!(r, Refusal::UnknownReference { row, name } if row == "z" && name == "later"),
        ),
        (
            "division by zero",
            json!({"id": "z", "status": "derived", "formula": "c / 0"}),
            |r| matches!(r, Refusal::DivisionByZero { row } if row == "z"),
        ),
        (
            "unbalanced formula",
            json!({"id": "z", "status": "derived", "formula": "(c * 2"}),
            |r| matches!(r, Refusal::BadFormula { row, .. } if row == "z"),
        ),
    ];
    for (why, patch, expect) in cases {
        let mut row = json!({"id": "z", "symbol": "z", "name": "z", "unit": "1", "status": "cited", "authority": "A", "num": "1", "den": "1", "fibre": "both"});
        for (k, v) in patch.as_object().expect("object") {
            row[k] = v.clone();
        }
        let err = Table::parse(&table_json(vec![row], vec![])).expect_err(why);
        assert!(err.iter().any(expect), "{why}: {err:?}");
    }
}

#[test]
fn a_value_beyond_f64_is_refused_where_the_rust_form_needs_it() {
    let row = json!({"id": "huge", "symbol": "h", "name": "h", "unit": "1", "status": "cited", "authority": "A", "num": "10^400", "den": "1", "fibre": "both"});
    let t = Table::parse(&table_json(vec![row], vec![])).expect("the exact value is representable");
    let repo = Repo {
        name: "umst-formal".into(),
    };
    let err = outputs(&t, &repo, &Parity::default()).expect_err("the Rust form needs an f64");
    assert!(
        err.contains(&Refusal::NotRepresentable {
            owner: "huge".into()
        }),
        "{err:?}"
    );
}

const L4: [&str; 4] = ["lean", "coq", "agda", "haskell"];

fn parity() -> Parity {
    let stmt = |id: &str, absent: bool| {
        let lang = |n: &str, f: &str| {
            if absent {
                json!({"absent": "reason"})
            } else {
                json!({"name": n, "file": f})
            }
        };
        json!({"id": id, "statement": "s", "lean": {"name": format!("T.{id}"), "file": "Lean/T.lean"},
            "coq": lang("pos", "Coq/T.v"), "agda": lang("pos", "Agda/T.agda"), "haskell": lang("prop_pos", "Haskell/test/TProps.hs")})
    };
    Parity::parse(&json!({"statements": [stmt("pos", false), stmt("leanOnly", true)]}).to_string())
        .expect("parity parses")
}

fn bound(patch: Value) -> Value {
    let mut b = json!({"id": "b", "kind": "bound", "symbol": "x", "quantity": "q", "unit": "Pa",
        "lower": {"num": "0", "den": "1", "strict": false}, "upper": null, "theorem": "T.pos", "languages": L4});
    for (k, v) in patch.as_object().expect("object") {
        b[k] = v.clone();
    }
    b
}

fn problems(bs: Vec<Value>) -> Vec<Refusal> {
    Table::parse(&table_json(vec![], bs))
        .expect("the table parses")
        .bound_problems(&parity())
}

fn has(ps: &[Refusal], want: BoundRefusal) -> bool {
    ps.iter()
        .any(|p| matches!(p, Refusal::Bound { reason, .. } if *reason == want))
}

#[test]
fn a_well_formed_bound_passes() {
    assert_eq!(problems(vec![bound(json!({}))]), vec![]);
    assert_eq!(problems(vec![bound(json!({"unit": null}))]), vec![]);
}

#[test]
fn each_malformed_bound_is_refused_with_its_own_case() {
    let zero = |strict| json!({"num": "0", "den": "1", "strict": strict});
    let cases: Vec<(&str, Value, BoundRefusal)> = vec![
        (
            "kind",
            bound(json!({"kind": "value"})),
            BoundRefusal::KindNotBound,
        ),
        (
            "duplicate",
            bound(json!({"id": "c"})),
            BoundRefusal::DuplicateId,
        ),
        (
            "no endpoint",
            bound(json!({"lower": null})),
            BoundRefusal::NoEndpoint,
        ),
        (
            "empty",
            bound(json!({"upper": zero(true)})),
            BoundRefusal::EmptyInterval,
        ),
        (
            "unitless",
            bound(json!({"unit": null, "lower": {"num": "1", "den": "2", "strict": false}})),
            BoundRefusal::UnitlessNonzero,
        ),
        (
            "theorem",
            bound(json!({"theorem": "T.missing"})),
            BoundRefusal::TheoremNotInParity {
                theorem: "T.missing".into(),
            },
        ),
        (
            "languages",
            bound(json!({"theorem": "T.leanOnly"})),
            BoundRefusal::LanguagesDiffer {
                declared: L4.map(String::from).to_vec(),
                stated: vec!["lean".into()],
            },
        ),
        (
            "row",
            bound(json!({"row": "nowhere"})),
            BoundRefusal::RowNotInTable {
                row: "nowhere".into(),
            },
        ),
        (
            "unit",
            bound(json!({"row": "c"})),
            BoundRefusal::UnitMismatch {
                row: "c".into(),
                row_unit: "m s⁻¹".into(),
                bound_unit: Some("Pa".into()),
            },
        ),
        (
            "outside",
            bound(
                json!({"row": "c", "unit": "m s⁻¹", "upper": {"num": "2", "den": "1", "strict": false}}),
            ),
            BoundRefusal::RowOutside {
                row: "c".into(),
                value: "3".into(),
            },
        ),
    ];
    for (why, b, want) in cases {
        let ps = problems(vec![b]);
        assert!(has(&ps, want.clone()), "{why}: wanted {want:?} in {ps:?}");
    }
}

#[test]
fn a_bound_on_a_row_is_admitted_by_its_strictness() {
    let on_row = |strict| {
        bound(
            json!({"row": "c", "unit": "m s⁻¹", "lower": {"num": "3", "den": "1", "strict": strict}}),
        )
    };
    assert_eq!(problems(vec![on_row(false)]), vec![]);
    assert!(!problems(vec![on_row(true)]).is_empty());
    let b = Bound {
        id: "b".into(),
        kind: "bound".into(),
        symbol: "x".into(),
        quantity: "q".into(),
        unit: Some("Pa".into()),
        lower: Some(Endpoint {
            at: Q::from(BigInt::from(-1)),
            strict: true,
        }),
        upper: Some(Endpoint {
            at: Q::new(BigInt::from(1), BigInt::from(2)),
            strict: false,
        }),
        theorem: "T.pos".into(),
        languages: vec![],
        row: None,
    };
    let q = |n: i64, d: i64| Q::new(BigInt::from(n), BigInt::from(d));
    let got: Vec<bool> = [q(-1, 1), q(-999, 1000), q(1, 2), q(5001, 10000)]
        .iter()
        .map(|v| admitted(&b, v))
        .collect();
    assert_eq!(got, vec![false, true, true, false]);
    assert_eq!(interval(&b), "(-1, 1/2]");
}

// ------------------------------------------------------------------------------------------------- exact arithmetic

#[test]
fn the_nearest_double_is_correctly_rounded() {
    let q = |n: i64, d: i64| Q::new(BigInt::from(n), BigInt::from(d));
    for n in (-300i64..300).step_by(7) {
        for d in [1i64, 3, 7, 10, 49, 1000, 65537] {
            let got = to_f64("t", &q(n, d)).expect("finite");
            assert_eq!(got, n as f64 / d as f64, "{n}/{d}");
        }
    }
    let big_den = Q::new(BigInt::from(1), big("t", "10^30").expect("integer"));
    assert_eq!(to_f64("t", &big_den).expect("finite"), 1e-30);
    assert_eq!(
        to_f64("t", &Q::from(big("t", "602214076*10^15").expect("integer"))).expect("finite"),
        6.02214076e23
    );
}

#[test]
fn an_endpoint_rounds_into_its_interval() {
    let third = Q::new(BigInt::from(1), BigInt::from(3));
    let lo = rounded_into("t", &third, true).expect("finite");
    let hi = rounded_into("t", &third, false).expect("finite");
    assert!(
        Q::from_float(lo).expect("finite") >= third,
        "a lower endpoint rounds up"
    );
    assert!(
        Q::from_float(hi).expect("finite") <= third,
        "an upper endpoint rounds down"
    );
    assert_eq!(hi.next_up(), lo, "the two roundings are adjacent doubles");
    let exact = Q::from(BigInt::from(2));
    assert_eq!(
        rounded_into("t", &exact, true).expect("finite"),
        2.0,
        "an exact endpoint stays"
    );
}

#[test]
fn doubles_print_as_the_oracle_prints_them() {
    for unprintable in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        assert!(
            matches!(f64_text(unprintable), Err(Refusal::NotRepresentable { .. })),
            "{unprintable}"
        );
    }
    for (x, text) in [
        (6.62607015e-34, "6.62607015e-34"),
        (1.0, "1.0"),
        (299792458.0, "299792458.0"),
        (1e16, "1e16"),
        (1e15, "1000000000000000.0"),
        (0.0001, "0.0001"),
        (0.00001, "1e-5"),
        (1.5, "1.5"),
        (-2.5e-7, "-2.5e-7"),
        (0.0, "0.0"),
    ] {
        assert_eq!(f64_text(x).expect("finite"), text);
        assert_eq!(text.parse::<f64>().expect("parses"), x);
    }
}

#[test]
fn scientific_notation_rounds_half_even_and_terminates() {
    let q = |n: i64, d: i64| Q::new(BigInt::from(n), BigInt::from(d));
    assert_eq!(scientific(&q(3, 2), None), "1.5");
    assert_eq!(scientific(&q(-1, 8000), None), "-1.25 × 10⁻⁴");
    assert_eq!(scientific(&q(1, 3), Some(12)), "3.33333333333 × 10⁻¹");
    assert_eq!(scientific(&q(25, 1), Some(1)), "2 × 10¹");
    assert_eq!(scientific(&q(35, 1), Some(1)), "4 × 10¹");
}

#[test]
fn an_integer_expression_is_exact_and_bounded() {
    assert_eq!(
        big("t", "602214076*10^15").expect("ok"),
        BigInt::from(602214076u64) * BigInt::from(10u64).pow(15)
    );
    assert_eq!(big("t", "-3").expect("ok"), BigInt::from(-3));
    assert!(matches!(
        big("t", "2^100001"),
        Err(Refusal::ExponentTooLarge { .. })
    ));
    assert!(matches!(big("t", "2^x"), Err(Refusal::BadInteger { .. })));
}

// ------------------------------------------------------------------------------------------------- text helpers

#[test]
fn wrapping_matches_textwrap() {
    let text = "alpha beta gamma delta epsilon zeta eta theta iota kappa lambda mu";
    assert_eq!(
        wrap(text, 20),
        vec![
            "alpha beta gamma",
            "delta epsilon zeta",
            "eta theta iota kappa",
            "lambda mu"
        ]
    );
    assert_eq!(wrap("abcdefghij kl", 4), vec!["abcd", "efgh", "ij", "kl"]);
    assert_eq!(wrap("  x", 10), vec!["  x"]);
}

#[test]
fn the_readme_block_is_replaced_and_a_missing_block_is_reported() {
    let md = "intro\n<!-- constants:begin -->\nold\n<!-- constants:end -->\noutro\n";
    assert_eq!(
        readme_update(md, "new"),
        ReadmeState::Updated(
            "intro\n<!-- constants:begin -->\nnew\n<!-- constants:end -->\noutro\n".into()
        )
    );
    assert_eq!(
        readme_update(
            "intro\n<!-- constants:begin -->\nnew\n<!-- constants:end -->\n",
            "new"
        ),
        ReadmeState::Current
    );
    assert_eq!(readme_update("no block", "new"), ReadmeState::NoBlock);
}

#[test]
fn the_repository_is_the_lake_package() {
    let cases = [
        ("import Lake\npackage «umst-formal» where\n", "umst-formal"),
        (
            "package umst-formal-double-slit\n",
            "umst-formal-double-slit",
        ),
    ];
    for (lakefile, expected) in cases {
        assert_eq!(
            Repo::from_lakefile(lakefile).expect("a package").name,
            expected
        );
    }
}

#[test]
fn the_selftest_finds_a_generator_that_carries_every_stated_uncertainty() {
    assert_eq!(selftest(), Vec::<String>::new());
}

// ------------------------------------------------------------------------------------------------- the command

fn run_cli(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_constants-gen"))
        .args(args)
        .output()
        .expect("constants-gen runs")
}

#[test]
fn check_refuses_a_stale_or_missing_file_by_path_and_write_repairs_it() {
    let root = root();
    let tree = Tree::read(&root);
    let g = tree.generate().expect("generates");
    let dir = scratch("cli");
    put(&dir, "constants/constants.json", &tree.constants);
    for (rel, text) in [
        ("formal_parity.json", &tree.parity),
        ("Lean/lakefile.lean", &tree.lakefile),
        ("README.md", &tree.readme),
    ] {
        put(&dir, rel, text.as_deref().expect("committed"));
    }
    let missing = "Coq/Constants/Bounds.v";
    let stale_path = "Lean/Constants/SI.lean";
    for (path, text) in &g.files {
        if path == missing {
            continue;
        }
        put(
            &dir,
            path,
            &if path == stale_path {
                format!("{text}-- one byte more\n")
            } else {
                text.clone()
            },
        );
    }
    let d = dir.to_str().expect("utf8");
    let out = run_cli(&["--check", "--root", d]);
    let err = String::from_utf8_lossy(&out.stderr).into_owned();
    assert!(!out.status.success(), "a stale tree is refused");
    assert!(
        err.contains(stale_path) && err.contains(missing),
        "both paths are named: {err}"
    );
    assert!(
        !err.contains("Agda/Constants/SI.agda"),
        "a current file is not named: {err}"
    );

    let out = run_cli(&["--write", "--root", d]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(String::from_utf8_lossy(&out.stdout).contains(stale_path));
    let out = run_cli(&["--check", "--root", d]);
    assert!(
        out.status.success(),
        "the written tree is current: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let out = run_cli(&["--write", "--root", d]);
    assert!(
        String::from_utf8_lossy(&out.stdout).contains("nothing changed"),
        "a second write changes nothing"
    );
    assert_eq!(
        read(&dir, missing).as_deref(),
        g.files
            .iter()
            .find(|(p, _)| p == missing)
            .map(|(_, t)| t.as_str())
    );
}

#[test]
fn the_command_refuses_a_missing_mode_and_a_missing_table() {
    let out = run_cli(&[]);
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("no mode given"));
    let dir = scratch("empty");
    let out = run_cli(&["--check", "--root", dir.to_str().expect("utf8")]);
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("constants/constants.json"));
}

#[test]
fn at_the_sibling_root_the_rust_generator_departs_from_the_oracle_by_the_superseded_si_files_only()
{
    // CONSTANTS-GEN-EMITS-ONLY-WHAT-EACH-ROOT-CARRIES: the frozen oracle still writes the sibling's Coq and Agda SI,
    // which FORMAL-KNOWING-TWIN-LAW-IMPORT moved to superseded/; the Rust generator does not, and that is the one
    // divergence at that root, named as a typed value
    let root = root();
    let constants = read(&root, "constants/constants.json").expect("table");
    let inputs = Inputs {
        constants_json: &constants,
        parity_json: None,
        lakefile: "package «umst-formal-double-slit» where\n",
        readme: None,
    };
    let oracle = generate_oracle_layer(&inputs).expect("oracle layer");
    let rust = generate(&inputs).expect("rust");
    let dropped: Vec<&str> = oracle
        .files
        .iter()
        .map(|(p, _)| p.as_str())
        .filter(|p| !rust.files.iter().any(|(q, _)| q == p))
        .collect();
    assert_eq!(dropped, SIBLING_SUPERSEDED_ORACLE_PATHS.to_vec());
    let expected_sibling_paths = [
        "Haskell/src/UMST/Constants/SI.hs",
        "Haskell/src/UMST/Constants/Integers.hs",
    ];
    for (p, text) in &rust.files {
        assert!(expected_sibling_paths.contains(&p.as_str()), "{p}");
        // a file the oracle also writes is the oracle's text; the sibling's Haskell Integers module (integer rows)
        // is the one carried file the oracle never writes
        match oracle.files.iter().find(|(q, _)| q == p) {
            Some((_, t)) => assert_eq!(t, text, "{p} is the oracle's text"),
            None => assert_eq!(
                p, "Haskell/src/UMST/Constants/Integers.hs",
                "{p} is a carried file the oracle does not write"
            ),
        }
    }
}
