// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! `G8` (`135w`) integration tests for `formal-parity bind-check`:
//! verifies runtime Rust `fn`/`trait` signatures against 4-language formal specs and proves
//! fail-closed refusal on missing items, arity drift, 4-language formal arity drift, and
//! trait-method drift.

use formal_parity::bind_check::{
    check_statement_binding, extract_formal_decl_signature, extract_rust_item_signature,
    BindCheckFault, FormalDeclKind, RustItemKind,
};
use std::collections::BTreeSet;
use std::fs;
use std::path::PathBuf;

fn unique_temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "umst-formal-g8-{tag}-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp test dir");
    dir
}

#[test]
fn extract_rust_and_four_language_signatures_and_refuse_drift() {
    let rust_src = r#"
        // fn fake_commented(a: u64) -> u64 { a }
        pub trait ReplicaCoalgebra {
            fn admit(&mut self, seq: u64) -> bool;
            fn frontier(&self) -> u64;
        }

        pub fn enforce_barrier(temp_milli: i64, limit_milli: i64, uses: u64) -> bool {
            temp_milli <= limit_milli && uses < 100
        }

        pub fn drifted_barrier(temp_milli: i64, limit_milli: i64) -> bool {
            temp_milli <= limit_milli
        }
    "#;

    let lean_src = "def enforceBarrier (tempMilli : Int) (limitMilli : Int) (uses : Nat) : Bool := true\n";
    let coq_src = "Definition enforceBarrier (tempMilli limitMilli : Z) (uses : nat) : bool := true.\n";
    let agda_src = "enforceBarrier : Int → Int → Nat → Bool\n";
    let hs_src = "enforceBarrier :: Int -> Int -> Word64 -> Bool\n";
    let hs_drifted = "enforceBarrier :: Int -> Int -> Bool\n";

    let rust_fn = extract_rust_item_signature(rust_src, "envelope::enforce_barrier")
        .expect("extract Rust fn");
    assert_eq!(
        rust_fn.kind,
        RustItemKind::Fn {
            non_self_params: 3,
            total_params: 3,
            has_self: false,
            has_return_type: true,
            returns_witness: true,
        }
    );

    let lean_sig =
        extract_formal_decl_signature("lean", lean_src, "UMST.enforceBarrier").expect("lean");
    let coq_sig =
        extract_formal_decl_signature("coq", coq_src, "enforceBarrier").expect("coq");
    let agda_sig =
        extract_formal_decl_signature("agda", agda_src, "enforceBarrier").expect("agda");
    let hs_sig =
        extract_formal_decl_signature("haskell", hs_src, "enforceBarrier").expect("haskell");
    for sig in [&lean_sig, &coq_sig, &agda_sig, &hs_sig] {
        assert_eq!(
            sig.kind,
            FormalDeclKind::Function {
                arity: 3,
                returns_unit: false,
            }
        );
    }

    let no_methods = BTreeSet::new();

    // 1. Exact 4-language + Rust parity passes with 0 faults.
    let clean = check_statement_binding(
        "urge.barrier.enforce",
        "umst-urge",
        "envelope::enforce_barrier",
        Some(&rust_fn),
        &[lean_sig.clone(), coq_sig.clone(), agda_sig.clone(), hs_sig.clone()],
        &no_methods,
    );
    assert!(clean.is_empty(), "expected 0 faults, got {clean:?}");

    // 2. Rust fn arity drift (2 vs 3) is refused fail-closed.
    let rust_drifted = extract_rust_item_signature(rust_src, "envelope::drifted_barrier")
        .expect("extract drifted fn");
    let arity_faults = check_statement_binding(
        "urge.barrier.enforce",
        "umst-urge",
        "envelope::drifted_barrier",
        Some(&rust_drifted),
        &[lean_sig.clone(), coq_sig.clone(), agda_sig.clone(), hs_sig],
        &no_methods,
    );
    assert!(
        arity_faults
            .iter()
            .any(|f| matches!(f, BindCheckFault::ArityDrift { formal_arity: 3, rust_non_self_params: 2, .. })),
        "expected ArityDrift, got {arity_faults:?}"
    );

    // 3. 4-language formal arity drift (Haskell 2 vs Lean 3) is refused fail-closed.
    let hs_bad =
        extract_formal_decl_signature("haskell", hs_drifted, "enforceBarrier").expect("hs bad");
    let formal_drift = check_statement_binding(
        "urge.barrier.enforce",
        "umst-urge",
        "envelope::enforce_barrier",
        Some(&rust_fn),
        &[lean_sig, coq_sig, agda_sig, hs_bad],
        &no_methods,
    );
    assert!(
        formal_drift
            .iter()
            .any(|f| matches!(f, BindCheckFault::FormalArityDrift { arity_a: 3, arity_b: 2, .. })),
        "expected FormalArityDrift, got {formal_drift:?}"
    );

    // 4. Missing Rust item is refused fail-closed.
    let missing_faults = check_statement_binding(
        "urge.barrier.missing",
        "umst-urge",
        "envelope::does_not_exist",
        None,
        &[],
        &no_methods,
    );
    assert!(
        missing_faults
            .iter()
            .any(|f| matches!(f, BindCheckFault::MissingRustItem { .. })),
        "expected MissingRustItem, got {missing_faults:?}"
    );

    // 5. Rust trait method parity & fail-closed missing trait method refusal.
    let rust_trait =
        extract_rust_item_signature(rust_src, "ReplicaCoalgebra").expect("extract trait");
    let mut required = BTreeSet::new();
    required.insert("admit".to_string());
    required.insert("frontier".to_string());
    let trait_ok = check_statement_binding(
        "urge.replica.coalgebra",
        "umst-urge",
        "ReplicaCoalgebra",
        Some(&rust_trait),
        &[],
        &required,
    );
    assert!(trait_ok.is_empty(), "expected clean trait, got {trait_ok:?}");

    required.insert("seal_witness".to_string());
    let trait_drift = check_statement_binding(
        "urge.replica.coalgebra",
        "umst-urge",
        "ReplicaCoalgebra",
        Some(&rust_trait),
        &[],
        &required,
    );
    assert!(
        trait_drift.iter().any(|f| matches!(
            f,
            BindCheckFault::TraitMethodDrift { missing_methods, .. }
            if missing_methods == &vec!["seal_witness".to_string()]
        )),
        "expected TraitMethodDrift, got {trait_drift:?}"
    );
}

#[test]
fn cli_bind_check_passes_clean_and_refuses_drifted_and_missing_bindings() {
    let ws = unique_temp_dir("cli");
    let formal_dir = ws.join("umst").join("umst-formal");
    let rust_dir = ws.join("umst").join("umst-demo").join("src");
    fs::create_dir_all(formal_dir.join("Lean")).expect("mkdir Lean");
    fs::create_dir_all(formal_dir.join("Coq")).expect("mkdir Coq");
    fs::create_dir_all(formal_dir.join("Agda")).expect("mkdir Agda");
    fs::create_dir_all(formal_dir.join("Haskell")).expect("mkdir Haskell");
    fs::create_dir_all(&rust_dir).expect("mkdir rust src");

    fs::write(
        formal_dir.join("Lean/Gate.lean"),
        "def gateAdmit (x : Int) (y : Int) : Bool := true\n",
    )
    .expect("write lean");
    fs::write(
        formal_dir.join("Coq/Gate.v"),
        "Definition gateAdmit (x y : Z) : bool := true.\n",
    )
    .expect("write coq");
    fs::write(
        formal_dir.join("Agda/Gate.agda"),
        "gateAdmit : Int → Int → Bool\n",
    )
    .expect("write agda");
    fs::write(
        formal_dir.join("Haskell/Gate.hs"),
        "gateAdmit :: Int -> Int -> Bool\n",
    )
    .expect("write haskell");

    fs::write(
        rust_dir.join("lib.rs"),
        "pub fn gate_admit(x: i64, y: i64) -> bool { x <= y }\n",
    )
    .expect("write rust lib");

    let manifest = formal_dir.join("formal_parity.json");
    fs::write(
        &manifest,
        r#"{
  "schema": "umst_formal_parity_v1",
  "statements": [
    {
      "id": "demo.gate_admit",
      "lean": { "name": "gateAdmit", "file": "Lean/Gate.lean" },
      "coq": { "name": "gateAdmit", "file": "Coq/Gate.v" },
      "agda": { "name": "gateAdmit", "file": "Agda/Gate.agda" },
      "haskell": { "name": "gateAdmit", "file": "Haskell/Gate.hs" },
      "consumer": { "crate": "umst-demo", "item": "gate_admit" }
    }
  ]
}"#,
    )
    .expect("write manifest");

    // 1. Clean run -> EXIT 0 and JSON ok=true.
    let out_ok = formal_parity::run(
        &[
            "bind-check".to_string(),
            "--workspace".to_string(),
            ws.display().to_string(),
            "--json".to_string(),
        ],
        &ws,
    );
    assert_eq!(out_ok.code, 0, "expected EXIT 0, got stdout={} stderr={}", out_ok.stdout, out_ok.stderr);
    let parsed_ok: serde_json::Value = serde_json::from_str(&out_ok.stdout).expect("parse json");
    assert_eq!(parsed_ok["ok"], serde_json::Value::Bool(true));
    assert_eq!(parsed_ok["bindings_checked"], serde_json::json!(1));
    assert_eq!(parsed_ok["formal_specs_checked"], serde_json::json!(4));

    // 2. Mutate Rust fn arity (2 -> 1) -> EXIT 1 fail-closed with ArityDrift.
    fs::write(
        rust_dir.join("lib.rs"),
        "pub fn gate_admit(x: i64) -> bool { x >= 0 }\n",
    )
    .expect("write drifted rust lib");
    let out_drift = formal_parity::run(
        &[
            "bind-check".to_string(),
            "--workspace".to_string(),
            ws.display().to_string(),
            "--json".to_string(),
        ],
        &ws,
    );
    assert_eq!(out_drift.code, 1, "expected EXIT 1 on arity drift");
    assert!(
        out_drift.stdout.contains("ArityDrift"),
        "expected ArityDrift in stdout: {}",
        out_drift.stdout
    );

    // 3. Remove Rust fn -> EXIT 1 fail-closed with MissingRustItem.
    fs::write(rust_dir.join("lib.rs"), "pub const UNRELATED: u64 = 1;\n")
        .expect("write missing rust lib");
    let out_missing = formal_parity::run(
        &[
            "bind-check".to_string(),
            "--workspace".to_string(),
            ws.display().to_string(),
        ],
        &ws,
    );
    assert_eq!(out_missing.code, 1, "expected EXIT 1 on missing item");
    assert!(
        out_missing.stdout.contains("MissingRustItem"),
        "expected MissingRustItem in stdout: {}",
        out_missing.stdout
    );

    // 4. Manifest with 0 consumer bindings must refuse fail-closed (EXIT 2, Charter §9:106).
    let empty_manifest = ws.join("empty_parity.json");
    fs::write(
        &empty_manifest,
        r#"{"schema":"umst_formal_parity_v1","statements":[]}"#,
    )
    .expect("write empty manifest");
    let out_empty = formal_parity::run(
        &[
            "bind-check".to_string(),
            "--manifest".to_string(),
            empty_manifest.display().to_string(),
            "--workspace".to_string(),
            ws.display().to_string(),
        ],
        &ws,
    );
    assert_eq!(out_empty.code, 2, "expected EXIT 2 when 0 bindings checked");

    let _ = fs::remove_dir_all(&ws);
}

#[test]
fn cfg_test_item_does_not_satisfy_production_binding_and_self_uses_total_params() {
    let ws = unique_temp_dir("cfg_test");
    let formal_dir = ws.join("umst").join("umst-formal");
    let rust_dir = ws.join("umst").join("umst-demo").join("src");
    fs::create_dir_all(formal_dir.join("Lean")).expect("mkdir Lean");
    fs::create_dir_all(&rust_dir).expect("mkdir rust src");

    fs::write(
        formal_dir.join("Lean/Demo.lean"),
        "def helperOnlyInTests (x : Int) : Int := x\n",
    )
    .expect("write lean");
    fs::write(
        rust_dir.join("lib.rs"),
        "pub fn prod_fn() -> bool { true }\n#[cfg(test)]\nmod tests {\n    pub fn helper_only_in_tests(x: i64) -> i64 { x }\n}\n",
    )
    .expect("write rust");
    fs::write(
        formal_dir.join("formal_parity.json"),
        r#"{
  "schema": "umst_formal_parity_v1",
  "statements": [
    {
      "id": "demo.test_only",
      "lean": { "name": "helperOnlyInTests", "file": "Lean/Demo.lean" },
      "consumer": { "crate": "umst-demo", "item": "helper_only_in_tests" }
    }
  ]
}"#,
    )
    .expect("write manifest");

    let out = formal_parity::run(
        &[
            "bind-check".to_string(),
            "--workspace".to_string(),
            ws.display().to_string(),
        ],
        &ws,
    );
    assert_eq!(out.code, 1, "cfg(test) item must NOT satisfy production binding");
    assert!(
        out.stdout.contains("MissingRustItem"),
        "expected MissingRustItem, got: {}",
        out.stdout
    );

    // Method with `&self` + 1 explicit arg has total_params=2; formal arity=1 must refuse ArityDrift.
    let method_src = "impl Foo { pub fn step(&self, x: i64) -> i64 { x } }\n";
    let rust_method =
        extract_rust_item_signature(method_src, "Foo::step").expect("extract method");
    let lean_arity1 = extract_formal_decl_signature("lean", "def step (x : Int) : Int := x\n", "step")
        .expect("lean arity 1");
    let drift = check_statement_binding(
        "demo.method_self",
        "umst-demo",
        "Foo::step",
        Some(&rust_method),
        &[lean_arity1],
        &BTreeSet::new(),
    );
    assert!(
        drift.iter().any(|f| matches!(
            f,
            BindCheckFault::ArityDrift {
                formal_arity: 1,
                rust_total_params: 2,
                ..
            }
        )),
        "method with &self must compare against total_params (2 != 1), got {drift:?}"
    );

    let _ = fs::remove_dir_all(&ws);
}

#[test]
fn live_umst_formal_manifest_binds_cleanly() {
    let formal_root = formal_parity::formal_root();
    let manifest = formal_root.join("formal_parity.json");
    if !manifest.is_file() {
        return;
    }
    // Workspace root is two levels above `umst/umst-formal`.
    let Some(ws_root) = formal_root.parent().and_then(|p| p.parent()) else {
        return;
    };
    if !ws_root.join("umst").join("umst-urge").is_dir() {
        return;
    }
    let out = formal_parity::run(
        &[
            "bind-check".to_string(),
            "--manifest".to_string(),
            manifest.display().to_string(),
            "--workspace".to_string(),
            ws_root.display().to_string(),
            "--json".to_string(),
        ],
        ws_root,
    );
    assert_eq!(
        out.code, 0,
        "live umst-formal/formal_parity.json bind-check must exit 0, got stdout={} stderr={}",
        out.stdout, out.stderr
    );
    let parsed: serde_json::Value = serde_json::from_str(&out.stdout).expect("parse live json");
    assert_eq!(parsed["ok"], serde_json::Value::Bool(true));
    assert_eq!(parsed["fault_count"], serde_json::json!(0));
    assert!(
        parsed["statements_checked"].as_u64().expect("statements_checked") >= 800,
        "expected >= 800 statements checked: {parsed}"
    );
    assert!(
        parsed["bindings_checked"].as_u64().expect("bindings_checked") >= 500,
        "expected >= 500 consumer bindings checked: {parsed}"
    );
}
