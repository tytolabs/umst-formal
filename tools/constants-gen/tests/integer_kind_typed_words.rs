// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! CONSTANTS-EXACT-INTEGER-KIND-TO-TYPED-WORDS: an exact integer row of constants/constants.json reaches Rust as a
//! typed machine word (never an `f64`) and Lean, Coq, Agda and Haskell as an exact integer; a stated value is
//! re-derived and refused when it departs from its derivation; a value outside its word, a non-invertible modulus,
//! a theorem without its cell and a reference to no row are typed refusals naming the row; the proof link is
//! `Derived` only when every named theorem is stated in four languages. A table without integer rows generates
//! exactly what it generated before. The rows here are synthetic; the PQ cells add the real ones.

use constants_gen::integers::{
    inv_mod, IntegerRefusal, Integers, HOME_PATHS, PQ_ARITH_DECLARATION, RUST_BLOCK_START,
    // sibling Haskell path checked by literal in test
};
use constants_gen::{generate, Generated, Inputs, Refusal};
use num_bigint::BigInt;
use serde_json::{json, Value};
use std::path::{Path, PathBuf};
use std::process::Command;

fn root() -> PathBuf {
    match std::env::var("UMST_FORMAL_ROOT") {
        Ok(r) => PathBuf::from(r),
        Err(_) => Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."),
    }
}

fn read(rel: &str) -> String {
    std::fs::read_to_string(root().join(rel)).unwrap_or_else(|e| panic!("{rel} is committed: {e}"))
}

/// The committed table with a synthetic authority and these integer rows.
fn table_with(rows: Value) -> Value {
    let mut t: Value = serde_json::from_str(&read("constants/constants.json")).expect("JSON");
    t["authorities"]["StdA"] = json!("Standard A (2024): section 1, the modulus and root");
    t["integers"] = rows;
    t
}

fn rows() -> Value {
    json!([
        {"id": "tQ", "symbol": "q", "name": "a prime modulus", "word": "u16", "status": "cited",
         "authority": "StdA", "value": "3329", "theorems": ["t.q_prime", "t.td_sound"], "cell": "CELL-FIELD"},
        {"id": "tEta", "symbol": "η", "name": "a small parameter", "word": "u8", "status": "definition",
         "authority": "StdA", "value": "2"},
        {"id": "tN", "symbol": "n", "name": "a degree", "word": "u16", "status": "definition",
         "authority": "StdA", "value": "256"},
        {"id": "tLog2R", "symbol": "log₂ R", "name": "a word size", "word": "u32", "status": "policy",
         "value": "16", "reason": "16-bit lanes", "theorems": ["t.word"], "cell": "CELL-REDUCE"},
        {"id": "tQinv", "symbol": "q⁻¹", "name": "the inverse of q modulo 2^16, signed", "word": "i16",
         "status": "derived", "derive": {"op": "inv_mod_pow2_signed", "args": ["tQ", "tLog2R"]},
         "theorems": ["t.montgomery"], "cell": "CELL-REDUCE"},
        {"id": "tScale", "symbol": "128⁻¹", "name": "a scale", "word": "u16", "status": "cited",
         "authority": "StdA", "value": "3303", "derive": {"op": "inv_mod", "args": ["128", "tQ"]}},
        {"id": "tR", "symbol": "R mod q", "name": "2^16 mod q", "word": "u16", "status": "derived",
         "derive": {"op": "pow2_mod", "args": ["tLog2R", "tQ"]}},
        {"id": "tScaleMont", "symbol": "128⁻¹·R", "name": "the scale in Montgomery form", "word": "u16",
         "status": "derived", "derive": {"op": "mul_mod", "args": ["tScale", "tR", "tQ"]}}
    ])
}

fn gen(t: &Value, parity: &str, lakefile: &str) -> Result<Generated, Vec<Refusal>> {
    let text = t.to_string();
    generate(&Inputs {
        constants_json: &text,
        parity_json: Some(parity),
        lakefile,
        readme: None,
    })
}

fn file<'a>(g: &'a Generated, path: &str) -> &'a str {
    g.files
        .iter()
        .find(|(p, _)| p == path)
        .map(|(_, t)| t.as_str())
        .unwrap_or_else(|| panic!("{path}"))
}

fn home(t: &Value, parity: &str) -> Generated {
    gen(t, parity, &read("Lean/lakefile.lean")).expect("the synthetic table generates")
}

#[test]
fn a_table_without_integer_rows_generates_what_it_generated_before() {
    // the committed table with its integer rows removed (none at this cell; the PQ cells add theirs)
    let mut t: Value = serde_json::from_str(&read("constants/constants.json")).expect("JSON");
    if let Some(top) = t.as_object_mut() {
        top.remove("integers");
    }
    let g = home(&t, &read("formal_parity.json"));
    for p in HOME_PATHS {
        assert!(
            g.files.iter().all(|(q, _)| q != p),
            "{p} is not emitted without rows"
        );
    }
    let lib = file(&g, "constants-rs/src/lib.rs");
    assert!(!lib.contains("pub mod pq_arith;") && !lib.contains("pub mod integers"));
    // the committed crate root is this one, plus the integers block and pq_arith declaration when rows exist
    let committed = read("constants-rs/src/lib.rs");
    let without = match committed.split_once(RUST_BLOCK_START) {
        Some((head, _)) => head.replacen(PQ_ARITH_DECLARATION, "", 1),
        None => committed.clone(),
    };
    assert_eq!(lib, without);
}

#[test]
fn rows_reach_rust_as_typed_words_and_four_languages_as_exact_integers() {
    let g = home(&table_with(rows()), &read("formal_parity.json"));
    let lib = file(&g, "constants-rs/src/lib.rs");
    for line in [
        "    pub const T_Q: u16 = 3329;",
        "    pub const T_QINV: i16 = -3327;",
        "    pub const T_SCALE_MONT: u16 = 512;",
        "    pub const T_LOG2R: u32 = 16;",
        "    pub const T_ETA: u8 = 2;",
        "pub mod pq_arith;",
    ] {
        assert!(lib.contains(line), "{line}\n{lib}");
    }
    assert!(
        !lib.contains("f64 = 3329"),
        "no integer row becomes a float"
    );
    let [lean, coq, agda, hs] = HOME_PATHS.map(|p| file(&g, p).to_string());
    assert!(
        lean.contains("def tQ : Nat := 3329") && lean.contains("def tQinv : Int := -3327"),
        "{lean}"
    );
    assert!(
        coq.contains("Definition tQinv : Z := (-3327).")
            && coq.contains("Definition tN : Z := 256."),
        "{coq}"
    );
    assert!(
        agda.contains("tQinv = -[1+ 3326 ]") && agda.contains("tQ = 3329"),
        "{agda}"
    );
    assert!(
        hs.contains("tQinv = (-3327)") && hs.contains("tQ :: Integer"),
        "{hs}"
    );
    let ints = Integers::parse(&table_with(rows()).to_string()).expect("rows");
    assert_eq!(
        ints.values["tScaleMont"],
        BigInt::from(512),
        "128⁻¹·2^16 mod 3329 = 2^9"
    );
}

#[test]
fn the_sibling_repository_gets_the_haskell_form_only() {
    let g = gen(
        &table_with(rows()),
        &read("formal_parity.json"),
        "package «umst-formal-double-slit» where\n",
    )
    .expect("generates");
    assert!(file(&g, "Haskell/src/UMST/Constants/Integers.hs").contains("tQ = 3329"));
    for p in HOME_PATHS {
        assert!(g.files.iter().all(|(q, _)| q != p), "{p}");
    }
}

#[test]
fn the_generated_crate_root_with_integer_rows_is_rustfmt_clean() {
    let g = home(&table_with(rows()), &read("formal_parity.json"));
    let dir = std::env::temp_dir().join(format!("integer-kind-fmt-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("scratch dir");
    std::fs::write(dir.join("lib.rs"), file(&g, "constants-rs/src/lib.rs")).expect("write");
    std::fs::write(
        dir.join("evidence.rs"),
        file(&g, "constants-rs/src/evidence.rs"),
    )
    .expect("write");
    std::fs::write(dir.join("pq_arith.rs"), "//! stub\n").expect("write");
    let out = Command::new(std::env::var("RUSTFMT").unwrap_or_else(|_| "rustfmt".into()))
        .args(["--check", "--edition", "2021"])
        .arg(dir.join("lib.rs"))
        .output()
        .expect("rustfmt runs");
    assert!(
        out.status.success(),
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

fn refused(t: &Value) -> Vec<Refusal> {
    Integers::parse(&t.to_string()).expect_err("the planted table is refused")
}

fn set(rows: &mut Value, id: &str, key: &str, v: Value) {
    let r = rows
        .as_array_mut()
        .expect("array")
        .iter_mut()
        .find(|r| r["id"] == id)
        .expect("row");
    r[key] = v;
}

#[test]
fn each_way_a_row_can_be_wrong_is_a_typed_refusal_naming_it() {
    let cases: Vec<(&str, &str, Value, Box<dyn Fn(&IntegerRefusal) -> bool>)> = vec![
        (
            "tScale",
            "value",
            json!("3302"),
            Box::new(
                |r| matches!(r, IntegerRefusal::StatedDisagreesWithDerivation { stated, derived } if stated == "3302" && derived == "3303"),
            ),
        ),
        (
            "tQ",
            "value",
            json!("65537"),
            Box::new(|r| matches!(r, IntegerRefusal::ValueOutsideWord { word: "u16", .. })),
        ),
        (
            "tEta",
            "value",
            json!("256"),
            Box::new(|r| matches!(r, IntegerRefusal::ValueOutsideWord { word: "u8", .. })),
        ),
        (
            "tQ",
            "cell",
            Value::Null,
            Box::new(|r| matches!(r, IntegerRefusal::TheoremWithoutCell)),
        ),
        (
            "tLog2R",
            "reason",
            json!(" "),
            Box::new(|r| matches!(r, IntegerRefusal::PolicyWithoutReason)),
        ),
        (
            "tN",
            "status",
            json!("guessed"),
            Box::new(|r| matches!(r, IntegerRefusal::UnknownStatus { .. })),
        ),
        (
            "tR",
            "derive",
            json!({"op": "pow2_mod", "args": ["tLog2R", "noSuchRow"]}),
            Box::new(
                |r| matches!(r, IntegerRefusal::UnknownReference { name } if name == "noSuchRow"),
            ),
        ),
    ];
    for (id, key, value, ok) in cases {
        let mut r = rows();
        set(&mut r, id, key, value.clone());
        let err = refused(&table_with(r));
        assert!(
            err.iter()
                .any(|e| matches!(e, Refusal::Integer { id: i, reason } if i == id && ok(reason))),
            "{id}.{key} = {value}: {err:?}"
        );
    }
    let mut r = rows();
    set(&mut r, "tQ", "value", json!("3328"));
    let err = refused(&table_with(r));
    assert!(err.iter().any(|e| matches!(e, Refusal::Integer { id, reason: IntegerRefusal::NotInvertible { .. } } if id == "tQinv")), "{err:?}");
    assert_eq!(inv_mod(&BigInt::from(3328), &BigInt::from(65536)), None);
}

fn parity_with(statements: &[(&str, usize)]) -> String {
    let mut p: Value = serde_json::from_str(&read("formal_parity.json")).expect("JSON");
    for (id, langs) in statements {
        let mut st = json!({"id": id, "statement": "synthetic"});
        for (k, lang) in ["lean", "coq", "agda", "haskell"].iter().enumerate() {
            st[*lang] = if k < *langs {
                json!({"name": format!("{}_{lang}", id.replace('.', "_")), "file": "F"})
            } else {
                json!({"absent": "not stated"})
            };
        }
        p["statements"].as_array_mut().expect("statements").push(st);
    }
    p.to_string()
}

#[test]
fn the_proof_link_is_derived_only_when_every_named_theorem_is_stated_in_four_languages() {
    let t = table_with(rows());
    let absent = "proof: Some(Evidence::Absent {\n                follow_up: follow_up(\"CELL-FIELD\"),\n            }),";
    let derived = "proof: Some(Evidence::Derived {\n                row: parity_row(\"t.q_prime\"),\n            }),";
    let lib = |p: &str| file(&home(&t, p), "constants-rs/src/lib.rs").to_string();
    assert!(lib(&read("formal_parity.json")).contains(absent));
    assert!(
        lib(&parity_with(&[("t.q_prime", 4)])).contains(absent),
        "one of two theorems is not enough"
    );
    assert!(
        lib(&parity_with(&[("t.q_prime", 4), ("t.td_sound", 3)])).contains(absent),
        "three languages are not enough"
    );
    let both = lib(&parity_with(&[("t.q_prime", 4), ("t.td_sound", 4)]));
    assert!(both.contains(derived), "{both}");
}
