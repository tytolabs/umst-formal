// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: AGPL-3.0-or-later
//! FORMAL-FFI-DIFFERENTIAL-RUNS-IN-PREFLIGHT-AND-CI: Rust and Haskell agree on one PQ table, and the
//! Rust-against-Haskell correspondence suite really runs.
//!
//! 1. `umst_ffi_pq_table()` parses and equals `PQ_TABLE`;
//! 2. every name in it, and the table function itself, is an exported symbol of the cdylib;
//! 3. the table equals the Present set `FFI.pqTable` declares, read from the `PQ-TABLE-HASKELL:` line that a run of
//!    the cabal suite umst-ffi-correspondence (`-f with-ffi`, linked against this build's cdylib) prints, and that
//!    run passes. A missing tool, a failed build or run, and a run past its time bound are typed refusals, never a
//!    pass.

use std::ffi::CStr;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::OnceLock;
use std::time::{Duration, Instant};
use umst_ffi::pq::{umst_ffi_pq_table, PQ_TABLE};

fn rust_table() -> Vec<String> {
    // SAFETY: the function returns a pointer to a static NUL-terminated string.
    let text = unsafe { CStr::from_ptr(umst_ffi_pq_table()) }
        .to_str()
        .expect("UTF-8 table");
    text.lines().map(str::to_string).collect()
}

#[test]
fn the_exported_table_parses_and_is_the_rust_table() {
    assert_eq!(
        rust_table(),
        PQ_TABLE.iter().map(|s| s.to_string()).collect::<Vec<_>>()
    );
}

#[derive(Debug)]
enum Refusal {
    CdylibAbsent {
        path: String,
    },
    ToolAbsent {
        tool: &'static str,
        detail: String,
    },
    RunFailed {
        what: String,
        code: Option<i32>,
        tail: String,
    },
    TimedOut {
        what: String,
        after_s: u64,
    },
    TableLineAbsent {
        tail: String,
    },
}

impl std::fmt::Display for Refusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Refusal::CdylibAbsent { path } => write!(f, "CdylibAbsent: {path}"),
            Refusal::ToolAbsent { tool, detail } => write!(f, "ToolAbsent: {tool}: {detail}"),
            Refusal::RunFailed { what, code, tail } => {
                write!(f, "RunFailed: {what} exited {code:?}\n{tail}")
            }
            Refusal::TimedOut { what, after_s } => write!(f, "TimedOut: {what} after {after_s} s"),
            Refusal::TableLineAbsent { tail } => {
                write!(f, "TableLineAbsent: no PQ-TABLE-HASKELL line\n{tail}")
            }
        }
    }
}

/// Run `cmd`, bounded by `limit`; stdout and stderr together.
fn bounded(
    mut cmd: Command,
    what: &str,
    tool: &'static str,
    limit: Duration,
) -> Result<String, Refusal> {
    let dir = std::env::temp_dir().join(format!("pq-ffi-{}-{}", tool, std::process::id()));
    std::fs::create_dir_all(&dir).expect("scratch");
    let (out_p, err_p) = (dir.join("out"), dir.join("err"));
    let mut child = cmd
        .stdout(Stdio::from(std::fs::File::create(&out_p).expect("out")))
        .stderr(Stdio::from(std::fs::File::create(&err_p).expect("err")))
        .spawn()
        .map_err(|e| Refusal::ToolAbsent {
            tool,
            detail: e.to_string(),
        })?;
    let start = Instant::now();
    let status = loop {
        if let Some(s) = child.try_wait().expect("wait") {
            break s;
        }
        if start.elapsed() > limit {
            let _ = child.kill();
            let _ = child.wait();
            return Err(Refusal::TimedOut {
                what: what.into(),
                after_s: limit.as_secs(),
            });
        }
        std::thread::sleep(Duration::from_millis(200));
    };
    let text = std::fs::read_to_string(&out_p).unwrap_or_default()
        + &std::fs::read_to_string(&err_p).unwrap_or_default();
    if status.success() {
        Ok(text)
    } else {
        let tail: Vec<&str> = text.lines().rev().take(40).collect();
        Err(Refusal::RunFailed {
            what: what.into(),
            code: status.code(),
            tail: tail.into_iter().rev().collect::<Vec<_>>().join("\n"),
        })
    }
}

/// A cdylib built now from the working tree, once per test run, in its own target under `CARGO_TARGET_TMPDIR`:
/// `cargo test` builds this crate as an rlib only, so the cdylib a previous build left in the target directory may
/// predate the table, and the outer cargo holds the lock on that target. Returns the directory holding the `.so`.
fn fresh_cdylib_dir() -> Result<PathBuf, String> {
    static BUILT: OnceLock<Result<PathBuf, String>> = OnceLock::new();
    BUILT
        .get_or_init(|| {
            let target = Path::new(env!("CARGO_TARGET_TMPDIR")).join("pq-ffi-cdylib");
            let manifest = Path::new(env!("CARGO_MANIFEST_DIR")).join("../Cargo.toml");
            let mut cargo = Command::new(option_env!("CARGO").unwrap_or("cargo"));
            cargo
                .args([
                    "build",
                    "--offline",
                    "--locked",
                    "-p",
                    "umst-ffi-bridge",
                    "--lib",
                    "--manifest-path",
                ])
                .arg(&manifest)
                .env("CARGO_TARGET_DIR", &target);
            bounded(
                cargo,
                "cargo build -p umst-ffi-bridge --lib",
                "cargo",
                Duration::from_secs(1800),
            )
            .map_err(|r| r.to_string())?;
            let dir = target.join("debug");
            let lib_name = format!("libumst_ffi{}", std::env::consts::DLL_SUFFIX);
            if dir.join(&lib_name).exists() {
                Ok(dir)
            } else {
                Err(format!(
                    "{}",
                    Refusal::CdylibAbsent {
                        path: dir.join(&lib_name).display().to_string()
                    }
                ))
            }
        })
        .clone()
}

#[test]
fn every_table_name_is_an_exported_symbol_of_the_cdylib() {
    let dir = fresh_cdylib_dir().unwrap_or_else(|r| panic!("{r}"));
    let lib_path = dir.join(format!("libumst_ffi{}", std::env::consts::DLL_SUFFIX));
    let mut nm = Command::new("nm");
    #[cfg(target_os = "macos")]
    nm.args(["-gU"]).arg(&lib_path);
    #[cfg(not(target_os = "macos"))]
    nm.args(["-D", "--defined-only"]).arg(&lib_path);
    let symbols = bounded(nm, "nm", "nm", Duration::from_secs(120))
        .unwrap_or_else(|r| panic!("{r}"));
    let exported: Vec<&str> = symbols
        .lines()
        .filter_map(|l| l.split_whitespace().last())
        .map(|s| s.strip_prefix('_').unwrap_or(s))
        .collect();
    for name in std::iter::once("umst_ffi_pq_table").chain(PQ_TABLE.iter().copied()) {
        assert!(
            exported.contains(&name),
            "{name} is not exported by {}",
            lib_path.display()
        );
    }
}

#[test]
fn the_haskell_suite_runs_and_declares_the_same_present_table() {
    let haskell = Path::new(env!("CARGO_MANIFEST_DIR")).join("../Haskell");
    let lib_dir = fresh_cdylib_dir().unwrap_or_else(|r| panic!("{r}"));
    let limit_s: u64 = std::env::var("UMST_FFI_CABAL_TIMEOUT_S")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(3600);
    let mut cabal = Command::new("cabal");
    cabal
        .current_dir(&haskell)
        .args([
            "test",
            "umst-ffi-correspondence",
            "-f",
            "with-ffi",
            "--test-show-details=direct",
        ])
        .arg(format!(
            "--builddir={}",
            lib_dir.join("cabal-ffi").display()
        ))
        .arg(format!("--extra-lib-dirs={}", lib_dir.display()))
        .env("LD_LIBRARY_PATH", &lib_dir);
    let out = bounded(
        cabal,
        "cabal test umst-ffi-correspondence -f with-ffi",
        "cabal",
        Duration::from_secs(limit_s),
    )
    .unwrap_or_else(|r| panic!("{r}"));
    let line = out
        .lines()
        .find_map(|l| l.strip_prefix("PQ-TABLE-HASKELL: "))
        .or_else(|| out.lines().any(|l| l == "PQ-TABLE-HASKELL:").then_some(""))
        .unwrap_or_else(|| {
            panic!(
                "{:?}",
                Refusal::TableLineAbsent {
                    tail: out.lines().rev().take(20).collect::<Vec<_>>().join("\n")
                }
            )
        });
    let mut haskell_present: Vec<String> = line
        .split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(str::to_string)
        .collect();
    haskell_present.sort();
    let mut rust = rust_table();
    rust.sort();
    assert_eq!(
        haskell_present, rust,
        "Haskell FFI.pqTable and umst_ffi_pq_table name different Present functions"
    );
}
