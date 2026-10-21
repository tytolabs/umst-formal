// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! The constants and refusals of the checker are typed: k_B comes from the umst-constants table (the proof-to-runtime
//! chain) and equals `umst_constants::BOLTZMANN` exactly; a constant the table cannot give, a catalog entry that names
//! nothing and a catalog key that is not text each return their typed refusal where the checker used to default them
//! (NaN, the empty string); and the two preflight gates the checker's first version broke hold again. Proof for cell
//! FORMAL-PARITY-CHECK-IN-RUST-REWORK.

use formal_parity::{
    boltzmann, boltzmann_from_rows, catalog_index, coordination_saving_joules, declared, formal_root,
    witness_grid_document, AnchorFault, ConstantRefusal, Json,
};
use serde_json::json;
use std::path::PathBuf;
use std::process::Command;
use umst_constants::{Kind, Row, BOLTZMANN, ROWS};

fn workspace() -> PathBuf {
    formal_root()
        .parent()
        .and_then(std::path::Path::parent)
        .expect("workspace root")
        .to_path_buf()
}

#[test]
fn k_b_is_the_umst_constants_value_exactly() {
    let k = boltzmann().expect("the table gives k_B");
    assert_eq!(k.float, BOLTZMANN, "the same f64, not a re-derived one");
    assert_eq!(
        (k.numerator, k.decimal_exponent),
        (1_380_649, 29),
        "the table's exact rational 1380649 / 10^29"
    );
    // the witness grid uses that value: one row is k_B T ln 2 I in the grid's evaluation order
    let joules = coordination_saving_joules(2.0, 300.0).expect("joules");
    assert_eq!(joules, BOLTZMANN * 300.0 * std::f64::consts::LN_2 * 2.0);
    let doc = witness_grid_document().expect("grid").render(2).expect("render");
    assert!(doc.contains("\"k_boltzmann_si_rational\": \"1380649/10^29\""), "{doc}");
}

fn rows_with(edit: impl Fn(&mut Row)) -> Vec<Row> {
    ROWS.iter()
        .map(|r| {
            let mut row = *r;
            if row.id == "boltzmann" {
                edit(&mut row);
            }
            row
        })
        .collect()
}

#[test]
fn a_constant_the_table_cannot_give_is_a_typed_refusal_never_nan() {
    let without: Vec<Row> = ROWS.iter().filter(|r| r.id != "boltzmann").copied().collect();
    assert_eq!(
        boltzmann_from_rows(&without),
        Err(ConstantRefusal::RowAbsent { id: "boltzmann".into() })
    );
    let bad_num = rows_with(|r| r.exact_num = "1.380649");
    assert!(matches!(
        boltzmann_from_rows(&bad_num),
        Err(ConstantRefusal::ExactValueMalformed { field: "numerator", .. })
    ));
    let bad_den = rows_with(|r| r.exact_den = "250");
    assert!(matches!(
        boltzmann_from_rows(&bad_den),
        Err(ConstantRefusal::ExactValueMalformed {
            field: "denominator",
            ..
        })
    ));
    let off_float = rows_with(|r| r.value = 1.380650e-23);
    assert_eq!(
        boltzmann_from_rows(&off_float),
        Err(ConstantRefusal::FloatDisagrees { id: "boltzmann".into() })
    );
    let other_kind = rows_with(|r| r.kind = Kind::Measured);
    assert!(
        boltzmann_from_rows(&other_kind).is_ok(),
        "the kind of the row does not change its value"
    );
    assert!(Json::Float(f64::NAN).render(2).is_err(), "NaN never reaches a document");
}

#[test]
fn a_catalog_entry_that_names_nothing_or_names_a_non_text_is_refused() {
    let ok = json!({"modules": [{"path": "Lean/A.lean", "declarations": {"theorems": ["t"]}}, {"module": "B"}]});
    let (modules, decls) = catalog_index(&ok).expect("a well-formed catalog");
    assert!(modules.contains("A") && modules.contains("B.lean") && decls.contains("t"));
    let unnamed = json!({"modules": [{"path": "Lean/A.lean"}, {"declarations": {}}]});
    assert_eq!(
        catalog_index(&unnamed),
        Err(AnchorFault::CatalogEntryUnnamed { entry: 1 })
    );
    let empty_names = json!({"entries": [{"path": "", "module": ""}]});
    assert_eq!(
        catalog_index(&empty_names),
        Err(AnchorFault::CatalogEntryUnnamed { entry: 0 })
    );
    let not_text = json!({"modules": [{"path": 7}]});
    assert_eq!(
        catalog_index(&not_text),
        Err(AnchorFault::CatalogKeyNotText { entry: 0, key: "path" })
    );
}

#[test]
fn a_lone_quote_is_a_plain_name_and_a_quoted_list_label_still_matches() {
    assert!(declared(
        "haskell",
        "\"checks_label\"",
        "checks = [(\"checks_label\", 1)]\n"
    ));
    assert!(
        !declared("haskell", "\"", "checks = [(\"\", 1)]\n"),
        "one quote is not a quoted label"
    );
    assert!(declared("haskell", "Mod.value", "value :: Int\n"));
}

#[test]
fn the_checker_source_holds_no_numeric_or_text_default_for_a_value_it_cannot_form() {
    let source = std::fs::read_to_string(formal_root().join("tools/formal-parity/src/lib.rs")).expect("lib.rs");
    for needle in [
        "unwrap_or(f64::NAN)",
        "K_BOLTZMANN_SI_RATIONAL",
        ".unwrap_or(\"\")",
        "k_boltzmann_si_float()",
    ] {
        assert!(!source.contains(needle), "{needle} is back in lib.rs");
    }
}

#[test]
fn the_double_slit_copy_of_the_parity_script_is_the_same_bytes_and_wording_matches_the_formal_state() {
    let formal =
        std::fs::read(workspace().join("umst/umst-formal/scripts/check_formal_parity.py")).expect("formal copy");
    let sibling = std::fs::read(workspace().join("umst/umst-formal-double-slit/scripts/check_formal_parity.py"))
        .expect("double-slit copy");
    assert_eq!(
        formal, sibling,
        "check_shared_lean_drift compares the two copies byte for byte"
    );
    assert!(String::from_utf8_lossy(&sibling).contains("Superseded by formal-parity (FORMAL-PARITY-CHECK-IN-RUST)"));
    // the wording gate's own patterns, read from the gate and applied to the checker's files (the gate itself lists
    // files with git, which a committed layout does not have)
    let probe = "import importlib.util,sys,pathlib\nspec=importlib.util.spec_from_file_location('g',sys.argv[1]);g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)\nbad=[f'{f}:{n}: {why}' for f in sys.argv[2:] for n,line in enumerate(pathlib.Path(f).read_text(encoding='utf-8').splitlines(),1) for rx,why in g.STALE if rx.search(line)]\nprint('\\n'.join(bad)); sys.exit(1 if bad else 0)";
    let root = formal_root();
    let checked: Vec<String> = [
        "src/lib.rs",
        "src/main.rs",
        "src/require.rs",
        "tests/parity_summary.rs",
        "tests/require_rows.rs",
        "tests/constants_and_refusals_typed.rs",
    ]
    .iter()
    .map(|f| root.join("tools/formal-parity").join(f).display().to_string())
    .collect();
    let wording = Command::new("python3")
        .arg("-I")
        .args(["-c", probe])
        .arg(root.join("scripts/check_stale_wording.py"))
        .args(&checked)
        .output()
        .expect("the wording probe runs");
    assert!(wording.status.success(), "{}", String::from_utf8_lossy(&wording.stdout));
}
