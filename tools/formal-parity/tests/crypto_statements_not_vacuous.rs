// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! FORMAL-CRYPTO-NO-VACUOUS-STATEMENT: the vacuity check refuses the four statements of umst-formal 379e62b1a, admits
//! their restatements, and finds nothing in the live Lean/Crypto tree.

use formal_parity::run;
use formal_parity::vacuity::{vacuity, VacuityFault};
use std::path::{Path, PathBuf};

const OLD_COLLISION: &str = "theorem SHA3Resistance (S : Scheme) (i₁ i₂ : S.Input) :\n    S.h i₁ = S.h i₂ → i₁ = i₂ ∨ True :=\n  fun _ => Or.inr trivial\n";
const OLD_EUF: &str = "structure Scheme where\n  forge     : PublicKey → List Message → Option Signature\n  unforgeable : ∀ (pk : PublicKey) (qs : List Message), forge pk qs = none ∨ True\n\ntheorem MLDSAUnforgeability (S : Scheme)\n    (pk : S.PublicKey) (qs : List S.Message) :\n    S.forge pk qs = none ∨ True :=\n  S.unforgeable pk qs\n";
const OLD_SIDE: &str = "theorem UpperBound (S : Spec) (c : S.Channel) (obs : S.AttackerObservation c) :\n    S.amplitude_bound c obs ≤ 1 ∨ True :=\n  Or.inl (S.amplitude_bound_le_one c obs)\n";

#[test]
fn the_old_statements_are_refused_by_file_and_line() {
    let f = |file: &str, line| VacuityFault::TrueDisjunct { file: file.into(), line };
    assert_eq!(vacuity(OLD_COLLISION, "Collision.lean"), vec![f("Collision.lean", 2)]);
    assert_eq!(vacuity(OLD_EUF, "EUF_CMA.lean"), vec![f("EUF_CMA.lean", 3), f("EUF_CMA.lean", 7)]);
    assert_eq!(vacuity(OLD_SIDE, "SideChannel.lean"), vec![f("SideChannel.lean", 2)]);
}

#[test]
fn each_variant_is_produced_and_comments_are_not_statements() {
    let src = "structure P where\n  ok : True\ndef w : P := { ok := True }\ntheorem t : 1 = 1 → True := fun _ => trivial\n-- a comment ∨ True\n/-- doc ∨ True -/\ntheorem real : (1 : Nat) = 1 := rfl\n";
    let got = vacuity(src, "X.lean");
    assert_eq!(
        got,
        vec![
            VacuityFault::TrueField { file: "X.lean".into(), line: 2 },
            VacuityFault::TrueAssigned { file: "X.lean".into(), line: 3 },
            VacuityFault::TrueConclusion { file: "X.lean".into(), line: 4 },
        ]
    );
    assert!(vacuity("theorem a : TrueX ∨ IsTrue := sorry\n", "Y.lean").is_empty());
}

fn crypto_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../Lean/Crypto")
}

#[test]
fn the_live_crypto_tree_has_no_vacuous_statement() {
    let mut read = 0;
    let mut faults = Vec::new();
    for entry in std::fs::read_dir(crypto_dir()).expect("Lean/Crypto is readable") {
        let path = entry.expect("entry").path();
        if path.extension().and_then(|e| e.to_str()) == Some("lean") {
            let text = std::fs::read_to_string(&path).expect("readable");
            faults.extend(vacuity(&text, &path.file_name().unwrap().to_string_lossy()));
            read += 1;
        }
    }
    assert!(read >= 7, "read {read} Crypto files; an empty scan proves nothing");
    assert!(faults.is_empty(), "vacuous statements: {faults:?}");
}

#[test]
fn a_planted_disjunct_in_a_copy_goes_red() {
    let live = std::fs::read_to_string(crypto_dir().join("SideChannel.lean")).expect("readable");
    let planted = live.replace("S.amplitude_bound c obs ≤ 1 :=", "S.amplitude_bound c obs ≤ 1 ∨ True :=");
    assert_ne!(live, planted, "the plant must change the text");
    assert!(matches!(vacuity(&planted, "SideChannel.lean").as_slice(), [VacuityFault::TrueDisjunct { .. }]));
}

/// The `vacuity` command over the live Crypto tree, over a planted copy, with no file and with a missing one.
#[test]
fn the_vacuity_command_reads_files_and_exits_by_their_faults() {
    let args = |v: &[&str]| v.iter().map(ToString::to_string).collect::<Vec<_>>();
    let mut live: Vec<String> = std::fs::read_dir(crypto_dir())
        .expect("Lean/Crypto is readable")
        .map(|e| e.expect("entry").file_name().to_string_lossy().into_owned())
        .filter(|n| n.ends_with(".lean"))
        .collect();
    live.sort();
    assert!(live.len() >= 7, "read {} Crypto files; an empty scan proves nothing", live.len());
    let out = run(&[vec!["vacuity".to_string()], live.clone()].concat(), &crypto_dir());
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    assert_eq!(out.stdout, format!("vacuity: {} files, 0 vacuous statements\n", live.len()));

    let dir = std::env::temp_dir().join(format!("vacuity-command-{}", std::process::id()));
    assert!(!dir.exists(), "fixture {} already exists", dir.display());
    std::fs::create_dir_all(&dir).expect("fixture directory");
    std::fs::write(dir.join("Old.lean"), OLD_EUF).expect("fixture file");
    let out = run(&args(&["vacuity", "Old.lean"]), &dir);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    assert_eq!(out.stderr, "TrueDisjunct: Old.lean:3\nTrueDisjunct: Old.lean:7\n");

    let out = run(&args(&["vacuity"]), Path::new("/"));
    assert_eq!(out.code, 2, "{}", out.stderr);
    assert!(out.stderr.contains("usage: vacuity needs FILE..."), "{}", out.stderr);
    let out = run(&args(&["vacuity", "Missing.lean"]), &dir);
    assert_eq!(out.code, 2, "{}", out.stderr);
}
