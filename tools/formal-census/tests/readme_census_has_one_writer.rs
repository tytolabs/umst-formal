// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: AGPL-3.0-or-later
//! The README census block has one writer, formal-census: its `--check` refuses a hand edit of the census line, and
//! `Admitted.` inside a Coq comment (here wrapped onto a line of its own, as the retired gen_readme_blocks.py census
//! counted it) is not an open proof.

use formal_census::{measure_formal_census, run_formal_census};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const COQ_WITH_WRAPPED_COMMENT: &str = "(* The law of this file. Zero Axiom, Parameter or\n   Admitted. *)\n\
Theorem t : True.\nProof.\n  exact I.\nQed.\n";

fn git(root: &Path, args: &[&str]) {
    let out = Command::new("git").args(args).current_dir(root).output().expect("git runs");
    assert!(out.status.success(), "git {args:?}: {}", String::from_utf8_lossy(&out.stderr));
}

fn fixture(name: &str) -> PathBuf {
    let root = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = fs::remove_dir_all(&root);
    for dir in ["Lean", "Coq"] {
        fs::create_dir_all(root.join(dir)).expect("dir");
    }
    fs::write(root.join("Lean/lakefile.lean"), "import Lake\nopen Lake DSL\npackage fixture\n").expect("lakefile");
    fs::write(root.join("Coq/Law.v"), COQ_WITH_WRAPPED_COMMENT).expect("coq");
    fs::write(root.join("README.md"), "# Fixture\n\n<!-- census:begin -->\nnot yet measured\n<!-- census:end -->\n")
        .expect("readme");
    git(&root, &["init", "-q"]);
    git(&root, &["add", "-A"]);
    root
}

fn run(root: &Path, args: &[&str]) -> (i32, String) {
    let args: Vec<String> = args.iter().map(|a| a.to_string()).collect();
    let out = run_formal_census(&args, root);
    (out.code, format!("{}{}", out.stdout, out.stderr))
}

#[test]
fn admitted_inside_a_wrapped_coq_comment_is_not_open() {
    let root = fixture("census_wrapped_admitted");
    let census = measure_formal_census(&root).expect("census measures");
    let coq = census.get("Coq").expect("Coq row");
    assert_eq!((coq.files, coq.proved, coq.open), (1, 1, 0));
}

#[test]
fn a_written_block_checks_and_a_hand_edit_of_the_census_line_is_refused() {
    let root = fixture("census_hand_edit");
    assert_eq!(run(&root, &["--write", "README.md"]).0, 0);
    let (code, out) = run(&root, &["--check", "README.md"]);
    assert_eq!(code, 0, "{out}");
    let readme = fs::read_to_string(root.join("README.md")).expect("readme");
    let coq_line = readme.lines().find(|l| l.starts_with("| Coq |")).expect("Coq census line").to_string();
    let hand = match coq_line.rfind("| 0 |") {
        Some(at) => format!("{}| 5 |{}", &coq_line[..at], &coq_line[at + "| 0 |".len()..]),
        None => panic!("the Coq line ends in its open count: {coq_line}"),
    };
    fs::write(root.join("README.md"), readme.replace(&coq_line, &hand)).expect("hand edit");
    let (code, out) = run(&root, &["--check", "README.md"]);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("census block is stale"), "{out}");
}
