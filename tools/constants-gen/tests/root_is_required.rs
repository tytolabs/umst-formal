// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! The repository root is a required argument of `constants-gen`: a run without `--root` is a typed refusal that reads
//! and writes nothing, whichever directory it starts in, and a run with `--root` writes only under that root. A binary
//! built in a shared target directory carries the path of the worktree that compiled it, so a default taken from the
//! build would write into that worktree from any other.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

fn repository() -> PathBuf {
    match std::env::var("UMST_FORMAL_ROOT") {
        Ok(r) => PathBuf::from(r),
        Err(_) => Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."),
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

/// The inputs of the generator, copied from the repository into `dir`.
fn seed(dir: &Path) {
    let from = repository();
    for rel in [
        "constants/constants.json",
        "formal_parity.json",
        "Lean/lakefile.lean",
        "README.md",
    ] {
        let text = std::fs::read_to_string(from.join(rel)).expect("committed input");
        let full = dir.join(rel);
        std::fs::create_dir_all(full.parent().expect("parent")).expect("mkdir");
        std::fs::write(full, text).expect("write");
    }
}

/// Every file under `dir` with its bytes, by relative path.
fn contents(dir: &Path) -> BTreeMap<String, Vec<u8>> {
    fn walk(base: &Path, at: &Path, out: &mut BTreeMap<String, Vec<u8>>) {
        for e in std::fs::read_dir(at).expect("readable") {
            let p = e.expect("entry").path();
            if p.is_dir() {
                walk(base, &p, out);
            } else {
                let rel = p.strip_prefix(base).expect("under base");
                out.insert(
                    rel.display().to_string(),
                    std::fs::read(&p).expect("readable file"),
                );
            }
        }
    }
    let mut out = BTreeMap::new();
    walk(dir, dir, &mut out);
    out
}

fn run_in(cwd: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_constants-gen"))
        .args(args)
        .current_dir(cwd)
        .output()
        .expect("constants-gen runs")
}

fn stderr(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).into_owned()
}

#[test]
fn a_run_without_a_root_is_refused_and_touches_nothing() {
    let start = scratch("without-root");
    seed(&start);
    let before = contents(&start);
    for mode in ["--check", "--write"] {
        let out = run_in(&start, &[mode]);
        assert!(!out.status.success(), "{mode} without --root is refused");
        let err = stderr(&out);
        assert!(
            err.contains("--root DIR is required"),
            "the refusal names the argument: {err}"
        );
        assert!(
            !err.contains("constants.json"),
            "the refusal comes before any input is read: {err}"
        );
        assert!(out.stdout.is_empty(), "nothing is reported as done");
    }
    assert_eq!(
        contents(&start),
        before,
        "the directory the run started in is unchanged"
    );
}

#[test]
fn a_root_given_twice_or_without_a_directory_is_refused() {
    let start = scratch("bad-root");
    let a = scratch("bad-root-a");
    let a = a.to_str().expect("utf8");
    let out = run_in(&start, &["--check", "--root", a, "--root", a]);
    assert!(!out.status.success());
    assert!(
        stderr(&out).contains("--root given twice"),
        "{}",
        stderr(&out)
    );
    let out = run_in(&start, &["--check", "--root"]);
    assert!(!out.status.success());
    assert!(
        stderr(&out).contains("--root needs a directory"),
        "{}",
        stderr(&out)
    );
}

#[test]
fn a_write_with_a_root_changes_only_that_root() {
    let target = scratch("write-target");
    let bystander = scratch("write-bystander");
    let start = scratch("write-start");
    seed(&target);
    seed(&bystander);
    seed(&start);
    let bystander_before = contents(&bystander);
    let start_before = contents(&start);
    let out = run_in(
        &start,
        &["--write", "--root", target.to_str().expect("utf8")],
    );
    assert!(out.status.success(), "{}", stderr(&out));
    let written = contents(&target);
    assert!(
        written.contains_key("Lean/Constants/SI.lean"),
        "the generated files appear under the root: {:?}",
        written.keys().take(8).collect::<Vec<_>>()
    );
    assert_eq!(
        contents(&bystander),
        bystander_before,
        "a sibling tree is unchanged"
    );
    assert_eq!(
        contents(&start),
        start_before,
        "the directory the run started in is unchanged"
    );
}
