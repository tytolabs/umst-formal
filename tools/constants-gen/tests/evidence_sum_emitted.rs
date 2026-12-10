// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! The sum emitted by the generator is the evidence sum of the charter's six forms, with the Definition split, in Rust, Lean, Coq,
//! Agda and Haskell: seven constructors in each, the compile-fail doctest for a derived form without its row, and the
//! module declaration in the crate root of constants-rs. The sibling repository, which holds no Lean module, gets none.

use constants_gen::{generate, Generated, Inputs, Refusal};
use std::path::{Path, PathBuf};
use std::process::Command;

fn root() -> PathBuf {
    match std::env::var("UMST_FORMAL_ROOT") {
        Ok(r) => PathBuf::from(r),
        Err(_) => Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."),
    }
}

/// The charter's six forms with the Definition split from Cited (section 3), in the order the sum declares them.
const CHARTER_FORMS: [&str; 7] = [
    "Derived",
    "Bounded",
    "Measured",
    "Cited",
    "Policy",
    "Definition",
    "Absent",
];

/// Where the sum is written, by language.
const EVIDENCE_FILES: [&str; 5] = [
    "constants-rs/src/evidence.rs",
    "Lean/Constants/Evidence.lean",
    "Coq/Constants/Evidence.v",
    "Agda/Constants/Evidence.agda",
    "Haskell/UMST/Constants/Evidence.hs",
];

fn read(root: &Path, rel: &str) -> Option<String> {
    std::fs::read_to_string(root.join(rel)).ok()
}

fn generated(root: &Path) -> Result<Generated, Vec<Refusal>> {
    let constants =
        read(root, "constants/constants.json").expect("constants/constants.json is committed");
    let parity = read(root, "formal_parity.json");
    let lakefile = read(root, "Lean/lakefile.lean");
    let readme = read(root, "README.md");
    generate(&Inputs {
        constants_json: &constants,
        parity_json: parity.as_deref(),
        lakefile: lakefile
            .as_deref()
            .expect("Lean/lakefile.lean is committed"),
        readme: readme.as_deref(),
    })
}

fn file<'a>(g: &'a Generated, path: &str) -> &'a str {
    g.files
        .iter()
        .find(|(p, _)| p == path)
        .map(|(_, t)| t.as_str())
        .unwrap_or_else(|| panic!("{path} is generated"))
}

/// The line that opens each constructor in a language: Lean and Agda write them in lower case, Coq prefixes Ev (Definition
/// is a keyword of Coq), Rust and Haskell write them as named.
fn opens(language: &str, name: &str) -> String {
    let lower = format!("{}{}", name[..1].to_lowercase(), &name[1..]);
    match language {
        "rust" => format!("    {name}"),
        "lean" => format!("  | {lower}"),
        "coq" => format!("  | Ev{name}"),
        "agda" => format!("  {lower} :"),
        "haskell" if name == "Derived" => "  = Derived".to_string(),
        "haskell" => format!("  | {name}"),
        other => panic!("{other}"),
    }
}

#[test]
fn every_language_names_the_seven_constructors() {
    let g = generated(&root()).expect("the committed table generates");
    for (language, path) in ["rust", "lean", "coq", "agda", "haskell"]
        .iter()
        .zip(EVIDENCE_FILES)
    {
        let text = file(&g, path);
        for name in CHARTER_FORMS {
            assert!(text.contains(&opens(language, name)), "{path} names {name}");
        }
    }
}

#[test]
fn the_rust_sum_has_exactly_the_charter_forms_and_the_value_of_a_bound_is_cited_or_measured() {
    let g = generated(&root()).expect("generates");
    let rs = file(&g, "constants-rs/src/evidence.rs");
    let body = rs
        .split("pub enum Evidence {")
        .nth(1)
        .and_then(|t| t.split("\n}\n").next())
        .expect("the Evidence enum");
    let variants: Vec<&str> = body
        .lines()
        .filter(|l| {
            l.starts_with("    ")
                && !l.starts_with("     ")
                && !l.trim_start().starts_with("///")
                && l.trim() != "},"
        })
        .map(|l| l.trim().split([' ', ',', '{']).next().unwrap_or(""))
        .collect();
    assert_eq!(variants, CHARTER_FORMS.to_vec());
    assert!(
        rs.contains("Bounded {\n        row: ParityRowId,\n        value: BoundedValue,\n    },")
    );
    assert!(rs.contains("Measured { stamp_digest: StampDigest }"));
    assert!(rs.contains("Absent { follow_up: FollowUp }"));
    assert!(rs.contains("Derived { row: ParityRowId }"));
}

#[test]
fn every_evidence_file_carries_the_proof_licence() {
    let g = generated(&root()).expect("generates");
    for path in EVIDENCE_FILES {
        assert!(
            file(&g, path).contains("SPDX-License-Identifier: Apache-2.0"),
            "{path} carries Apache-2.0"
        );
        assert!(
            !file(&g, path).contains("SPDX-License-Identifier: MIT"),
            "{path} carries no MIT line"
        );
    }
}

#[test]
fn the_rust_file_carries_the_compile_fail_doctests() {
    let g = generated(&root()).expect("generates");
    let rs = file(&g, "constants-rs/src/evidence.rs");
    assert!(rs.contains("//! ```compile_fail,E0063\n//! use umst_constants::evidence::Evidence;\n//! let _ = Evidence::Derived {};"));
    assert!(rs.contains("//! ```compile_fail\n//! use umst_constants::evidence::ParityRowId;"));
    assert!(
        rs.matches("//! ```").count() >= 6,
        "three fenced examples open and close"
    );
}

#[test]
fn the_crate_root_declares_the_module_and_the_sibling_repository_gets_none() {
    let g = generated(&root()).expect("generates");
    let lib = file(&g, "constants-rs/src/lib.rs");
    assert!(
        lib.contains("#![forbid(unsafe_code)]\n\npub mod evidence;\n\n"),
        "declared after the inner attributes"
    );
    assert_eq!(lib.matches("pub mod evidence;").count(), 1);
    assert!(
        lib.contains("pub use evidence::{BoundedValue, Evidence, EvidenceRefusal, FollowUp, ParityRowId, StampDigest};"),
        "the types are re-exported from the crate root"
    );
    let sibling = root().join("../umst-formal-double-slit");
    if sibling.join("constants/constants.json").is_file() {
        let s = generated(&sibling).expect("the sibling generates");
        assert!(
            s.files
                .iter()
                .all(|(p, _)| !EVIDENCE_FILES.contains(&p.as_str())),
            "no evidence file in the sibling"
        );
    }
}

#[test]
fn the_generated_rust_sum_compiles() {
    let g = generated(&root()).expect("generates");
    let dir =
        Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("evidence-sum-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("scratch dir");
    let src = dir.join("evidence.rs");
    std::fs::write(&src, file(&g, "constants-rs/src/evidence.rs")).expect("write");
    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".into());
    let out = Command::new(rustc)
        .args([
            "--edition",
            "2021",
            "--crate-type",
            "lib",
            "--crate-name",
            "evidence_probe",
            "--emit=metadata",
            "--deny",
            "warnings",
            "-o",
        ])
        .arg(dir.join("evidence.rmeta"))
        .arg(&src)
        .output()
        .expect("rustc runs");
    assert!(
        out.status.success(),
        "the generated evidence.rs does not compile: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn the_generated_rust_files_pass_rustfmt_check() {
    let g = generated(&root()).expect("generates");
    let src = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("evidence-fmt-{}", std::process::id()))
        .join("src");
    std::fs::create_dir_all(&src).expect("scratch dir");
    for (path, name) in [
        ("constants-rs/src/evidence.rs", "evidence.rs"),
        ("constants-rs/src/lib.rs", "lib.rs"),
    ] {
        std::fs::write(src.join(name), file(&g, path)).expect("write");
    }
    // a table with integer rows declares the hand-written pq_arith module; rustfmt needs a file behind it
    if file(&g, "constants-rs/src/lib.rs").contains("pub mod pq_arith;") {
        std::fs::write(src.join("pq_arith.rs"), "//! stub\n").expect("write");
    }
    // the crate root declares the module, so rustfmt reads both files
    let out = Command::new(std::env::var("RUSTFMT").unwrap_or_else(|_| "rustfmt".into()))
        .args(["--check", "--edition", "2021"])
        .arg(src.join("lib.rs"))
        .output()
        .expect("rustfmt runs");
    assert!(
        out.status.success(),
        "the generated crate is not rustfmt-clean:\n{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}
