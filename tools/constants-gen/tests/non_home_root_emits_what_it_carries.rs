// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! CONSTANTS-GEN-EMITS-ONLY-WHAT-EACH-ROOT-CARRIES: the sibling root (umst-formal-double-slit) gets only what it
//! carries, its Haskell forms and its README block; a target whose copy stands under superseded/ is refused as
//! `SupersededTarget{root, path}` and never written. The fixture root is laid out like double-slit at 916f9afd:
//! the shared table, the sibling's lakefile, a README with the constants markers, and its Coq and Agda SI under
//! superseded/.

use constants_gen::{generate, Inputs};
use std::path::{Path, PathBuf};
use std::process::Command;

fn read(rel: &str) -> String {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    std::fs::read_to_string(root.join(rel)).unwrap_or_else(|e| panic!("{rel} is committed: {e}"))
}

const SIBLING_LAKEFILE: &str =
    "import Lake\nopen Lake DSL\n\npackage «umst-formal-double-slit» where\n";

fn sibling_fixture(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("non-home-root-{tag}-{}", std::process::id()));
    let put = |rel: &str, text: &str| {
        let p = dir.join(rel);
        std::fs::create_dir_all(p.parent().expect("parent")).expect("dir");
        std::fs::write(p, text).expect("write");
    };
    put(
        "constants/constants.json",
        &read("constants/constants.json"),
    );
    put("Lean/lakefile.lean", SIBLING_LAKEFILE);
    put(
        "README.md",
        "# sibling\n\n<!-- constants:begin -->\n<!-- constants:end -->\n",
    );
    put("superseded/Coq/Constants/SI.v", "(* superseded *)\n");
    put("superseded/Agda/Constants/SI.agda", "-- superseded\n");
    dir
}

fn run_bin(mode: &str, root: &Path) -> (bool, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_constants-gen"))
        .args([mode, "--root"])
        .arg(root)
        .output()
        .expect("constants-gen runs");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    (out.status.success(), text)
}

#[test]
fn the_sibling_emission_set_is_its_haskell_forms_only() {
    let constants = read("constants/constants.json");
    let g = generate(&Inputs {
        constants_json: &constants,
        parity_json: None,
        lakefile: SIBLING_LAKEFILE,
        readme: None,
    })
    .expect("the committed table generates for the sibling");
    assert!(!g.files.is_empty(), "a non-degenerate output");
    let expected_sibling_paths = [
        "Haskell/src/UMST/Constants/SI.hs",
        "Haskell/src/UMST/Constants/Integers.hs",
    ];
    for (p, _) in &g.files {
        assert!(
            expected_sibling_paths.contains(&p.as_str()),
            "{p} is not a file the sibling carries"
        );
    }
}

#[test]
fn a_root_laid_out_like_double_slit_writes_then_checks_current() {
    let root = sibling_fixture("carries");
    let (ok, out) = run_bin("--write", &root);
    assert!(ok, "{out}");
    let (ok, out) = run_bin("--check", &root);
    assert!(ok && out.contains("OK: constants are current"), "{out}");
    assert!(root.join("Haskell/src/UMST/Constants/SI.hs").exists());
    for retired in ["Coq/Constants/SI.v", "Agda/Constants/SI.agda"] {
        assert!(
            !root.join(retired).exists(),
            "{retired} is not written back at the root"
        );
        let kept = std::fs::read_to_string(root.join("superseded").join(retired)).expect("kept");
        assert!(
            kept.contains("superseded"),
            "superseded/{retired} is untouched"
        );
    }
}

#[test]
fn a_target_under_superseded_is_a_typed_refusal_and_never_written() {
    let root = sibling_fixture("planted");
    let planted = root.join("superseded/Haskell/src/UMST/Constants/SI.hs");
    std::fs::create_dir_all(planted.parent().expect("parent")).expect("dir");
    std::fs::write(&planted, "-- superseded\n").expect("write");
    for mode in ["--check", "--write"] {
        let (ok, out) = run_bin(mode, &root);
        assert!(!ok, "{mode}: {out}");
        assert!(
            out.contains("Haskell/src/UMST/Constants/SI.hs: the root")
                && out.contains("superseded this target"),
            "{mode}: {out}"
        );
    }
    assert!(
        !root.join("Haskell/src/UMST/Constants/SI.hs").exists(),
        "a refused target is never written"
    );
}
