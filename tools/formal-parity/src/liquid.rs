// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! The liquid step: the Haskell twins that are LiquidHaskell refinement proofs are checked by building the private
//! cabal library [`LIQUID_COMPONENT`] under the LiquidHaskell GHC plugin, and the files it checked SAFE are recorded
//! with the SHA-256 of their text in the repository's liquid ledger ([`crate::coverage::LIQUID_LEDGER`]), which the
//! coverage ratchet reads ([`crate::coverage::TwinKind::LiquidChecked`]).
//!
//! Composition. Types: the component is a [`LiquidComponent`] (its source directories and modules), a check is a
//! [`LiquidRun`] (the verdict of each module and the [`Toolchain`] it ran under), and every way the step refuses is a
//! [`LiquidRefusal`], never a skipped module. Category: [`ledger_entries`] maps a run and the module texts to ledger
//! entries; [`stale_entries`] compares a committed ledger with a fresh run (the empty difference is the identity of
//! the check). Lambda: every function here is pure; running cabal, ghc and z3, reading files and the clock sit in the
//! command edge of the crate root.

use crate::coverage::{text_digest, LiquidLedger, LIQUID_LEDGER, LIQUID_SCHEMA};
use regex::Regex;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

/// The private cabal library whose modules the liquid step checks.
pub const LIQUID_COMPONENT: &str = "liquid-twins";

/// The cabal flag that makes [`LIQUID_COMPONENT`] buildable (it depends on liquidhaskell, which the plain build does
/// not install).
pub const LIQUID_FLAG: &str = "liquid";

/// The minimum Z3 version accepted by `liquid-check`: older builds (such as system Z3 4.8.12 on Linux) stall
/// LiquidHaskell to the 3600s cap on our twin modules, whereas Z3 >= 4.13.0 (e.g. 5.3.2) finishes in seconds.
pub const MIN_Z3_VERSION: (u32, u32, u32) = (4, 13, 0);

/// A way the liquid step refuses.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LiquidRefusal {
    /// The cabal file declares no `library liquid-twins` stanza, or the stanza names no module.
    ComponentAbsent { cabal: String },
    /// `cabal.project` pins no `with-compiler`, so the compiler LiquidHaskell is built for is unnamed.
    CompilerUnpinned,
    /// The build did not finish: the build's exit status and the tail of its output.
    BuildFailed { status: String, tail: String },
    /// A module of the component has no SAFE verdict in the build output (it was not checked, or was UNSAFE).
    ModuleNotSafe { module: String, verdict: String },
    /// The cabal plan of the build names no version of a package the toolchain records.
    PlanVersionAbsent { package: String },
    /// A toolchain program printed no version.
    VersionUnread { program: String, detail: String },
    /// The committed ledger differs from the fresh check: each file whose digest differs, is missing or is extra.
    LedgerStale { files: Vec<String> },
    /// The committed ledger is not a liquid ledger.
    LedgerMalformed { detail: String },
    /// A program the check runs (cabal, the pinned compiler, z3) is on no directory of PATH.
    ToolAbsent { program: String, searched: usize },
    /// Every `z3` found on PATH is older than [`MIN_Z3_VERSION`].
    Z3TooOld {
        path: String,
        found: String,
        minimum: String,
    },
    /// The build finished and printed no LiquidHaskell verdict: the plugin did not run on the component.
    PluginSilent,
    /// The check admitted no module, so it vouches for nothing.
    NoModuleChecked,
    /// Two consecutive clean fresh-build runs disagreed on a module's verdict.
    NonReproducibleLiquidSafe {
        module: String,
        run1_verdict: String,
        run2_verdict: String,
        stamp: String,
    },
}

impl fmt::Display for LiquidRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ComponentAbsent { cabal } => {
                write!(f, "LiquidComponentAbsent: {cabal} declares no `library {LIQUID_COMPONENT}` with modules")
            }
            Self::CompilerUnpinned => write!(f, "LiquidCompilerUnpinned: cabal.project pins no with-compiler"),
            Self::BuildFailed { status, tail } => write!(f, "LiquidBuildFailed: {status}\n{tail}"),
            Self::ModuleNotSafe { module, verdict } => write!(f, "LiquidModuleNotSafe: {module}: {verdict}"),
            Self::PlanVersionAbsent { package } => {
                write!(f, "LiquidPlanVersionAbsent: the cabal plan names no version of {package}")
            }
            Self::VersionUnread { program, detail } => write!(f, "LiquidVersionUnread: {program}: {detail}"),
            Self::LedgerStale { files } => write!(
                f,
                "LiquidLedgerStale: {LIQUID_LEDGER} differs from the fresh check at {}; rerun `formal-parity liquid-check --write`",
                files.join(", ")
            ),
            Self::LedgerMalformed { detail } => write!(f, "LiquidLedgerMalformed: {detail}"),
            Self::ToolAbsent { program, searched } => {
                write!(f, "LiquidToolAbsent: {program} is on none of the {searched} directories of PATH")
            }
            Self::Z3TooOld { path, found, minimum } => write!(
                f,
                "LiquidZ3TooOld: z3 at {path} reported `{found}`, below the minimum supported version {minimum}; install z3 {minimum} on PATH"
            ),
            Self::PluginSilent => write!(
                f,
                "LiquidPluginSilent: the build of {LIQUID_COMPONENT} printed no LIQUID verdict, so the LiquidHaskell plugin did not run"
            ),
            Self::NoModuleChecked => write!(f, "LiquidNoModuleChecked: the check admitted no module of {LIQUID_COMPONENT}"),
            Self::NonReproducibleLiquidSafe {
                module,
                run1_verdict,
                run2_verdict,
                stamp,
            } => write!(
                f,
                "NonReproducibleLiquidSafe [{stamp}]: module `{module}` disagreed across two clean fresh-build LiquidHaskell runs (run 1: {run1_verdict}, run 2: {run2_verdict}); fix the non-deterministic refinement or SMT query and re-run `formal-parity liquid-check --write`"
            ),
        }
    }
}

/// The source directories and modules of the cabal library [`LIQUID_COMPONENT`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LiquidComponent {
    pub source_dirs: Vec<String>,
    pub modules: Vec<String>,
}

/// The field values of `field` in a cabal stanza body: the text after `field:` and its continuation lines, which
/// cabal reads as the lines indented deeper than the field's own line (comment lines are skipped).
fn stanza_field(body: &[&str], field: &str) -> Vec<String> {
    let words = |t: &str| {
        t.split([',', ' '])
            .filter(|w| !w.is_empty())
            .map(str::to_string)
            .collect::<Vec<_>>()
    };
    let indent = |l: &str| l.len() - l.trim_start().len();
    let mut out = Vec::new();
    let mut field_indent: Option<usize> = None;
    for line in body {
        let trimmed = line.trim_start();
        if trimmed.is_empty() || trimmed.starts_with("--") {
            continue;
        }
        if let Some(at) = field_indent {
            if indent(line) > at {
                out.extend(words(trimmed));
                continue;
            }
            field_indent = None;
        }
        if let Some(rest) = trimmed
            .strip_prefix(field)
            .and_then(|r| r.trim_start().strip_prefix(':'))
        {
            field_indent = Some(indent(line));
            out.extend(words(rest));
        }
    }
    out
}

/// The component [`LIQUID_COMPONENT`] of the cabal file `text` (named `cabal` in a refusal).
///
/// # Errors
///
/// [`LiquidRefusal::ComponentAbsent`] when the file declares no such library with modules.
pub fn liquid_component(cabal: &str, text: &str) -> Result<LiquidComponent, LiquidRefusal> {
    let absent = || LiquidRefusal::ComponentAbsent {
        cabal: cabal.to_string(),
    };
    let lines: Vec<&str> = text.lines().collect();
    let head = format!("library {LIQUID_COMPONENT}");
    let at = lines
        .iter()
        .position(|l| l.trim_end() == head)
        .ok_or_else(absent)?;
    let body: Vec<&str> = lines[at + 1..]
        .iter()
        .take_while(|l| {
            l.is_empty() || l.starts_with(' ') || l.starts_with('\t') || l.starts_with("--")
        })
        .copied()
        .collect();
    let modules = stanza_field(&body, "exposed-modules");
    if modules.is_empty() {
        return Err(absent());
    }
    let mut source_dirs = stanza_field(&body, "hs-source-dirs");
    if source_dirs.is_empty() {
        source_dirs.push(".".to_string());
    }
    Ok(LiquidComponent {
        source_dirs,
        modules,
    })
}

/// The file that runs `program`: the program itself when it names a path, else the first directory of `path` (a PATH
/// value) holding it, as `is_file` judges; the number of directories searched comes with an absence.
///
/// # Errors
///
/// [`LiquidRefusal::ToolAbsent`] when no directory holds the program.
pub fn find_on_path(
    program: &str,
    path: Option<&std::ffi::OsStr>,
    is_file: &dyn Fn(&std::path::Path) -> bool,
) -> Result<std::path::PathBuf, LiquidRefusal> {
    let direct = std::path::Path::new(program);
    if program.contains('/') {
        return if is_file(direct) {
            Ok(direct.to_path_buf())
        } else {
            Err(LiquidRefusal::ToolAbsent {
                program: program.to_string(),
                searched: 0,
            })
        };
    }
    // An unset PATH is a search of no directory, refused below as an absence with zero directories searched.
    let dirs: Vec<std::path::PathBuf> = match path {
        Some(p) => std::env::split_paths(p).collect(),
        None => Vec::new(),
    };
    dirs.iter()
        .map(|d| d.join(program))
        .find(|candidate| is_file(candidate))
        .ok_or(LiquidRefusal::ToolAbsent {
            program: program.to_string(),
            searched: dirs.len(),
        })
}

/// A `z3` binary selected from `PATH` that meets [`MIN_Z3_VERSION`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedZ3 {
    pub path: std::path::PathBuf,
    pub version_line: String,
    pub version: (u32, u32, u32),
}

/// Parse a `z3 --version` output line (such as `"Z3 version 5.3.2 - 64 bit"` or `"Z3 version 4.8.12 - 64 bit"`)
/// into `(major, minor, patch)`.
#[must_use]
pub fn parse_z3_version(line: &str) -> Option<(u32, u32, u32)> {
    for token in line.split_whitespace() {
        let cleaned = token.trim_matches(|c: char| !c.is_ascii_digit() && c != '.');
        let mut parts = cleaned.split('.');
        let major = parts.next().and_then(|p| p.parse::<u32>().ok());
        let minor = parts.next().and_then(|p| p.parse::<u32>().ok());
        let patch = parts.next().and_then(|p| p.parse::<u32>().ok());
        if let (Some(maj), Some(min), Some(pat)) = (major, minor, patch) {
            return Some((maj, min, pat));
        }
    }
    None
}

/// Scan every `z3` binary candidate along `PATH` in order, returning the first whose parsed version meets
/// [`MIN_Z3_VERSION`].
///
/// # Errors
///
/// - [`LiquidRefusal::ToolAbsent`] when no `z3` exists on `PATH`.
/// - [`LiquidRefusal::Z3TooOld`] when one or more `z3` binaries exist on `PATH` and every readable one is below
///   [`MIN_Z3_VERSION`].
/// - [`LiquidRefusal::VersionUnread`] when `z3` exists on `PATH` but its `--version` output cannot be read or parsed.
pub fn select_z3_on_path(
    path: Option<&std::ffi::OsStr>,
    is_file: &dyn Fn(&std::path::Path) -> bool,
    version_of: &dyn Fn(&std::path::Path) -> Result<String, LiquidRefusal>,
) -> Result<SelectedZ3, LiquidRefusal> {
    let dirs: Vec<std::path::PathBuf> = match path {
        Some(p) => std::env::split_paths(p).filter(|d| !d.as_os_str().is_empty()).collect(),
        None => Vec::new(),
    };
    let mut found_any = false;
    let mut first_stale: Option<(std::path::PathBuf, String)> = None;
    let mut first_unread: Option<LiquidRefusal> = None;

    for dir in &dirs {
        let candidate = dir.join("z3");
        if !is_file(&candidate) {
            continue;
        }
        found_any = true;
        match version_of(&candidate) {
            Ok(line) => match parse_z3_version(&line) {
                Some(ver) if ver >= MIN_Z3_VERSION => {
                    return Ok(SelectedZ3 {
                        path: candidate,
                        version_line: line,
                        version: ver,
                    });
                }
                Some(_) => {
                    if first_stale.is_none() {
                        first_stale = Some((candidate, line));
                    }
                }
                None => {
                    if first_unread.is_none() {
                        first_unread = Some(LiquidRefusal::VersionUnread {
                            program: candidate.display().to_string(),
                            detail: format!("unparseable z3 --version output: {line}"),
                        });
                    }
                }
            },
            Err(err) => {
                if first_unread.is_none() {
                    first_unread = Some(err);
                }
            }
        }
    }

    if !found_any {
        return Err(LiquidRefusal::ToolAbsent {
            program: "z3".to_string(),
            searched: dirs.len(),
        });
    }
    if let Some((stale_path, found)) = first_stale {
        return Err(LiquidRefusal::Z3TooOld {
            path: stale_path.display().to_string(),
            found,
            minimum: format!(
                ">= {}.{}.{}",
                MIN_Z3_VERSION.0, MIN_Z3_VERSION.1, MIN_Z3_VERSION.2
            ),
        });
    }
    match first_unread {
        Some(err) => Err(err),
        None => Err(LiquidRefusal::ToolAbsent {
            program: "z3".to_string(),
            searched: dirs.len(),
        }),
    }
}

/// Prepend `dir` ahead of `path` so child processes (`cabal` / `liquid-fixpoint`) resolve the selected `z3` first.
///
/// # Errors
///
/// [`LiquidRefusal::VersionUnread`] if `std::env::join_paths` refuses the resulting `PATH`.
pub fn prepend_dir_to_path(
    dir: &std::path::Path,
    path: Option<&std::ffi::OsStr>,
) -> Result<std::ffi::OsString, LiquidRefusal> {
    let mut entries = vec![dir.to_path_buf()];
    if let Some(existing) = path {
        for d in std::env::split_paths(existing) {
            if !d.as_os_str().is_empty() && d != dir {
                entries.push(d);
            }
        }
    }
    std::env::join_paths(entries).map_err(|e| LiquidRefusal::VersionUnread {
        program: "z3".to_string(),
        detail: format!("failed to join PATH: {e}"),
    })
}

/// The lines of a build's output to show with its failure: the last `keep` non-blank lines after the colour escapes are
/// removed, so the colour resets and blank lines LiquidHaskell prints last never hide the error.
#[must_use]
pub fn failure_tail(output: &str, keep: usize) -> String {
    let plain = strip_colour(output);
    let lines: Vec<&str> = plain.lines().filter(|l| !l.trim().is_empty()).collect();
    lines[lines.len().saturating_sub(keep)..].join("\n")
}

/// `text` without its terminal colour escapes (`ESC [ … m`).
fn strip_colour(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '\u{1b}' && chars.peek() == Some(&'[') {
            for d in chars.by_ref() {
                if d == 'm' {
                    break;
                }
            }
        } else {
            out.push(c);
        }
    }
    out
}

/// The path of `module` under the source directory `dir` of the Haskell directory `haskell`, repository-relative.
#[must_use]
pub fn module_path(haskell: &str, dir: &str, module: &str) -> String {
    let rel = format!("{}.hs", module.replace('.', "/"));
    match dir.trim_end_matches('/') {
        "." | "" => format!("{haskell}/{rel}"),
        d => format!("{haskell}/{d}/{rel}"),
    }
}

/// The package name a cabal file declares (`name:`).
#[must_use]
pub fn package_name(cabal: &str) -> Option<String> {
    cabal
        .lines()
        .find_map(|l| l.strip_prefix("name:").map(|v| v.trim().to_string()))
        .filter(|v| !v.is_empty())
}

/// The build directory of the library [`LIQUID_COMPONENT`] of `package` in a cabal `plan.json`: prefers the
/// sub-library entry (`component-name == "lib:liquid-twins"`), falling back to the package's local main library
/// `dist-dir` with `l/liquid-twins` appended; `None` when the plan holds neither.
#[must_use]
pub fn liquid_component_dist_dir(plan: &Value, package: &str) -> Option<std::path::PathBuf> {
    let units = plan.get("install-plan")?.as_array()?;
    let sublib_name = format!("lib:{LIQUID_COMPONENT}");
    let sublib_dir = units.iter().find_map(|u| {
        let local = u.get("style").and_then(Value::as_str) == Some("local");
        let ours = u.get("pkg-name").and_then(Value::as_str) == Some(package);
        let sublib = u.get("component-name").and_then(Value::as_str) == Some(sublib_name.as_str());
        if local && ours && sublib {
            u.get("dist-dir")
                .and_then(Value::as_str)
                .map(std::path::PathBuf::from)
        } else {
            None
        }
    });
    if sublib_dir.is_some() {
        return sublib_dir;
    }
    units.iter().find_map(|u| {
        let local = u.get("style").and_then(Value::as_str) == Some("local");
        let ours = u.get("pkg-name").and_then(Value::as_str) == Some(package);
        let lib = u.get("component-name").and_then(Value::as_str) == Some("lib");
        if local && ours && lib {
            u.get("dist-dir")
                .and_then(Value::as_str)
                .map(|d| std::path::Path::new(d).join("l").join(LIQUID_COMPONENT))
        } else {
            None
        }
    })
}

/// Recursively remove every `.liquid` sidecar cache directory under `root` (skipping symlinks so
/// traversal never escapes `root`), returning the number of `.liquid` directories removed.
///
/// # Errors
///
/// Any filesystem error reading a directory or removing a `.liquid` cache directory.
pub fn purge_liquid_sidecar_dirs(root: &std::path::Path) -> Result<usize, std::io::Error> {
    let mut removed = 0usize;
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let entries = match std::fs::read_dir(&dir) {
            Ok(rd) => rd,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(e) => return Err(e),
        };
        for entry_res in entries {
            let entry = entry_res?;
            let ftype = entry.file_type()?;
            if ftype.is_symlink() || !ftype.is_dir() {
                continue;
            }
            let path = entry.path();
            if entry.file_name() == ".liquid" {
                std::fs::remove_dir_all(&path)?;
                removed += 1;
            } else {
                stack.push(path);
            }
        }
    }
    Ok(removed)
}

fn verdict_label(v: Option<&String>) -> String {
    match v {
        Some(s) => s.clone(),
        None => "absent".to_string(),
    }
}

/// Require two consecutive clean fresh-build LiquidHaskell runs to agree `SAFE` on every module of
/// `component`. Any disagreement between run 1 and run 2 refuses with
/// [`LiquidRefusal::NonReproducibleLiquidSafe`].
///
/// # Errors
///
/// - [`LiquidRefusal::NoModuleChecked`] when `component.modules` is empty.
/// - [`LiquidRefusal::NonReproducibleLiquidSafe`] when run 1 and run 2 disagree on any module.
/// - [`LiquidRefusal::ModuleNotSafe`] when both runs agree on a non-SAFE verdict.
pub fn require_two_fresh_safe_runs(
    component: &LiquidComponent,
    run1: &BTreeMap<String, String>,
    run2: &BTreeMap<String, String>,
    stamp: &str,
) -> Result<(), LiquidRefusal> {
    if component.modules.is_empty() {
        return Err(LiquidRefusal::NoModuleChecked);
    }
    for module in &component.modules {
        let v1 = run1.get(module);
        let v2 = run2.get(module);
        if v1 != v2 {
            return Err(LiquidRefusal::NonReproducibleLiquidSafe {
                module: module.clone(),
                run1_verdict: verdict_label(v1),
                run2_verdict: verdict_label(v2),
                stamp: stamp.to_string(),
            });
        }
        if v1.map(String::as_str) != Some("SAFE") {
            return Err(LiquidRefusal::ModuleNotSafe {
                module: module.clone(),
                verdict: verdict_label(v1),
            });
        }
    }
    Ok(())
}

/// The compiler `cabal.project` pins (`with-compiler: ghc-9.10.1`).
///
/// # Errors
///
/// [`LiquidRefusal::CompilerUnpinned`] when no uncommented `with-compiler` line names one.
pub fn pinned_compiler(project: &str) -> Result<String, LiquidRefusal> {
    project
        .lines()
        .filter(|l| !l.trim_start().starts_with("--"))
        .find_map(|l| {
            l.trim()
                .strip_prefix("with-compiler:")
                .map(|v| v.trim().to_string())
        })
        .filter(|v| !v.is_empty())
        .ok_or(LiquidRefusal::CompilerUnpinned)
}

/// The version of `package` in a cabal `plan.json` document.
///
/// # Errors
///
/// [`LiquidRefusal::PlanVersionAbsent`] when the plan names no version of it.
pub fn plan_version(plan: &Value, package: &str) -> Result<String, LiquidRefusal> {
    plan.get("install-plan")
        .and_then(Value::as_array)
        .and_then(|units| {
            units.iter().find_map(|u| {
                (u.get("pkg-name").and_then(Value::as_str) == Some(package))
                    .then(|| {
                        u.get("pkg-version")
                            .and_then(Value::as_str)
                            .map(str::to_string)
                    })
                    .flatten()
            })
        })
        .ok_or_else(|| LiquidRefusal::PlanVersionAbsent {
            package: package.to_string(),
        })
}

/// The toolchain a check ran under, each version as its program printed it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Toolchain {
    pub ghc: String,
    pub liquidhaskell: String,
    pub liquid_fixpoint: String,
    pub z3: String,
}

/// The verdict LiquidHaskell printed for each module the build compiled under the plugin: `SAFE`, `UNSAFE` or
/// `ERROR`, read from the `[i of n] Compiling M` line and the `LIQUID: <verdict>` line that follows it, after the
/// terminal colour escapes LiquidHaskell prints (an `ESC[0m` reset opens the next module's line) are removed.
///
/// # Errors
///
/// [`LiquidRefusal::BuildFailed`] when a verdict pattern does not compile.
pub fn module_verdicts(output: &str) -> Result<BTreeMap<String, String>, LiquidRefusal> {
    let bad = |e: regex::Error| LiquidRefusal::BuildFailed {
        status: "a verdict pattern does not compile".to_string(),
        tail: e.to_string(),
    };
    let compiling = Regex::new(r"^\[\s*\d+ of \d+\] Compiling (\S+)").map_err(bad)?;
    let verdict = Regex::new(r"LIQUID: (SAFE|UNSAFE|ERROR)").map_err(bad)?;
    let escape = Regex::new("\x1b\\[[0-9;]*m").map_err(bad)?;
    let plain = escape.replace_all(output, "");
    let mut out = BTreeMap::new();
    let mut current: Option<String> = None;
    for line in plain.lines() {
        if let Some(c) = compiling.captures(line) {
            current = Some(c[1].to_string());
        } else if let (Some(v), Some(m)) = (verdict.captures(line), current.as_ref()) {
            out.insert(m.clone(), v[1].to_string());
        }
    }
    Ok(out)
}

/// The lines LiquidHaskell printed for `module` in a build's `output`, at most `keep` of them: the lines between its
/// `Compiling` line and the next module's, and its error blocks (a line `<path of the module>.hs:L:C: error:` and the
/// indented lines that follow it, which cabal prints on the error stream after the whole output), colour escapes
/// removed and blank lines dropped: the failing refinement of an UNSAFE module.
#[must_use]
pub fn module_diagnostics(output: &str, module: &str, keep: usize) -> Vec<String> {
    let plain = strip_colour(output);
    let file = format!("{}.hs:", module.replace('.', "/"));
    let mut inside = false;
    let mut in_block = false;
    let mut lines: Vec<String> = Vec::new();
    for line in plain.lines() {
        let head = line.trim_start().starts_with('[') && line.contains(" Compiling ");
        let error_head = line.contains(&file) && line.trim_end().ends_with("error:");
        if head {
            inside = line.contains(&format!("Compiling {module} ")) || line.trim_end().ends_with(&format!("Compiling {module}"));
            in_block = false;
        } else if error_head {
            in_block = true;
            lines.push(line.trim_end().to_string());
        } else if in_block {
            if line.trim().is_empty() || line.starts_with(' ') {
                if !line.trim().is_empty() {
                    lines.push(line.trim_end().to_string());
                }
            } else {
                in_block = false;
            }
        } else if inside && !line.trim().is_empty() {
            lines.push(line.trim_end().to_string());
        }
    }
    lines.truncate(keep);
    lines
}

/// The read-only report of a check: one line per module of `component` with its verdict (`SAFE`, `UNSAFE`, `ERROR` or
/// `NO-VERDICT`), the failing refinement beneath each module that is not SAFE, and the stale ledger files as a note
/// beside the verdicts, never in their place.
#[must_use]
pub fn verdict_report(
    component: &LiquidComponent,
    verdicts: &BTreeMap<String, String>,
    build_output: &str,
    stale: &[String],
) -> String {
    let mut out = String::new();
    for module in &component.modules {
        let v = verdicts.get(module).map_or("NO-VERDICT", String::as_str);
        out.push_str(&format!("{v} {module}\n"));
        if v != "SAFE" {
            for l in module_diagnostics(build_output, module, 30) {
                out.push_str(&format!("    {l}\n"));
            }
        }
    }
    if !stale.is_empty() {
        out.push_str(&format!(
            "note: LiquidLedgerStale: {LIQUID_LEDGER} differs from this check at {}; `formal-parity liquid-check --write` records it\n",
            stale.join(", ")
        ));
    }
    out
}

/// True when every module of `component` carries a SAFE verdict in `verdicts`.
#[must_use]
pub fn all_safe(component: &LiquidComponent, verdicts: &BTreeMap<String, String>) -> bool {
    component.modules.iter().all(|m| verdicts.get(m).is_some_and(|v| v == "SAFE"))
}

/// One checked file: its repository path, module and SHA-256.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct LiquidEntry {
    pub file: String,
    pub module: String,
    pub sha256: String,
}

/// The ledger entries of a check: every module of `component` must carry a SAFE verdict in `verdicts`, and `text`
/// gives the source each digest is taken of (the text the build read).
///
/// # Errors
///
/// [`LiquidRefusal::ModuleNotSafe`] for the first module without a SAFE verdict.
pub fn ledger_entries(
    component: &LiquidComponent,
    verdicts: &BTreeMap<String, String>,
    files: &BTreeMap<String, (String, String)>,
) -> Result<Vec<LiquidEntry>, LiquidRefusal> {
    let mut out = Vec::new();
    for module in &component.modules {
        match verdicts.get(module).map(String::as_str) {
            Some("SAFE") => {}
            other => {
                return Err(LiquidRefusal::ModuleNotSafe {
                    module: module.clone(),
                    verdict: other.map_or_else(
                        || "no verdict in the build output".to_string(),
                        str::to_string,
                    ),
                })
            }
        }
        let (file, text) = files
            .get(module)
            .ok_or_else(|| LiquidRefusal::ModuleNotSafe {
                module: module.clone(),
                verdict: "its source file is unread".to_string(),
            })?;
        out.push(LiquidEntry {
            file: file.clone(),
            module: module.clone(),
            sha256: text_digest(text),
        });
    }
    if out.is_empty() {
        return Err(LiquidRefusal::NoModuleChecked);
    }
    out.sort();
    Ok(out)
}

/// The liquid-ledger document of `entries`, checked under `toolchain` at the wall time `checked_at_wall`.
#[must_use]
pub fn ledger_document(
    entries: &[LiquidEntry],
    toolchain: &Toolchain,
    checked_at_wall: &str,
) -> Value {
    serde_json::json!({
        "schema": LIQUID_SCHEMA,
        "rule": "Each entry is a Haskell file of the cabal library liquid-twins that LiquidHaskell checked SAFE, with the SHA-256 of the text it checked. formal-parity coverage counts a Haskell twin with a refinement signature as LiquidChecked only when its file's present text has the digest recorded here; formal-parity liquid-check --write is the one writer, and the preflight's liquid step reruns the check and refuses a ledger that differs (LiquidLedgerStale).",
        "checked_at_wall": checked_at_wall,
        "toolchain": {
            "ghc": toolchain.ghc,
            "liquidhaskell": toolchain.liquidhaskell,
            "liquid-fixpoint": toolchain.liquid_fixpoint,
            "z3": toolchain.z3,
        },
        "count": entries.len(),
        "entries": entries.iter().map(|e| serde_json::json!({
            "file": e.file, "module": e.module, "sha256": e.sha256, "result": "SAFE"
        })).collect::<Vec<_>>(),
    })
}

/// The files on which the committed `ledger` and a fresh check's `entries` disagree: a digest that differs, a file
/// the fresh check holds and the ledger lacks, or one the ledger holds and the fresh check lacks.
#[must_use]
pub fn stale_entries(ledger: &LiquidLedger, entries: &[LiquidEntry]) -> Vec<String> {
    let fresh: BTreeMap<&str, &str> = entries
        .iter()
        .map(|e| (e.file.as_str(), e.sha256.as_str()))
        .collect();
    let files: BTreeSet<&str> = fresh
        .keys()
        .copied()
        .chain(ledger.checked.keys().map(String::as_str))
        .collect();
    files
        .into_iter()
        .filter(|f| fresh.get(f).copied() != ledger.checked.get(*f).map(String::as_str))
        .map(str::to_string)
        .collect()
}
