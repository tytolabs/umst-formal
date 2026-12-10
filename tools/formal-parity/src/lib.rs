// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! The checks over `formal_parity.json` and the Lean sources of the formal repositories, in Rust.
//!
//! This crate is the successor of `scripts/check_formal_parity.py`, `scripts/check_lean_axioms.py`,
//! `scripts/export_coordination_cost_witness_grid.py`, `workspace/scripts/check_axiom_floor.py`,
//! `workspace/scripts/check_formal_anchor_resolve.py` and the two inline workflow extracts of
//! `workspace/bin/formal_preflight.sh`. The frozen scripts remain the differential oracle of
//! `tests/parity_summary.rs` until the Rust bin matches them on live inputs.
//!
//! Composition of the crate:
//!
//! - Types. Every refusal is a variant of a sum ([`ParityFault`], [`AxiomFault`], [`FloorFault`],
//!   [`AnchorFault`], [`JsonRefusal`], [`CommandRefusal`]). A language entry is the sum [`Entry`]
//!   (named, absent with its reason, or missing), never an `Option` standing in for a state, and an axiom tier is the
//!   sum [`AxiomTier`] from which its justification follows. Evidence form of the checks: Policy (the gates are
//!   thresholds the repository states); the physics they police is typed elsewhere.
//! - Category. Each check is a total function from its parsed inputs to a report, and the reports of several
//!   statements concatenate (the free monoid of faults). A command is the morphism arguments to [`CommandOutput`];
//!   [`run`] is the only place that reads files or the clock. The Lean scan is one functor from text to lines.
//! - Graph. The crate depends on `regex` and `serde_json` only: no UMST crate, so a public repository never
//!   depends on a private one, and umst-adk (which calls this crate) lies above it in the layer ranks.
//! - Exact arithmetic. Counts are `usize` and `u64` compared exactly; the Boltzmann constant of the witness grid is
//!   the exact rational 1380649 / 10^29 converted once at the render edge by a correctly rounded decimal parse, as the
//!   oracle's integer division is; its product with T, ln 2 and the information is the oracle's IEEE-754 expression
//!   (a fixture export, tier witnessed-not-proved, within one unit in the last place of the exact product).
//! - Lambda calculus. The parsing and checking functions are pure; reading files, listing directories and the wall
//!   clock appear only in [`run`] and the `load_*` functions it calls.

use regex::Regex;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

pub mod absent_cell;
pub mod bind_check;
pub mod consumer;
pub mod coverage;
pub mod liquid;
pub mod require;
pub mod vacuity;
pub use coverage::{coverage, CoverageFault, CoverageRefusal, DeclKind, LeanDecl, Rebaseline, TwinKind};
pub use require::{require_rows, RequireFault};
pub use vacuity::VacuityFault;

/// The four proof languages of a statement, in the order the checker visits them.
pub const LANGUAGES: [&str; 4] = ["lean", "coq", "agda", "haskell"];

/// The root of the umst-formal repository this crate lives in (two levels above `tools/formal-parity`).
#[must_use]
pub fn formal_root() -> PathBuf {
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
    manifest
        .parent()
        .and_then(Path::parent)
        .map_or_else(|| manifest.to_path_buf(), Path::to_path_buf)
}

// ---------------------------------------------------------------------------------------------------------------
// JSON text as the Python oracle writes it: key order kept, ASCII only, floats by repr.
// ---------------------------------------------------------------------------------------------------------------

/// A JSON value with its key order kept, rendered as `json.dumps(…, indent=N)` renders it.
#[derive(Debug, Clone, PartialEq)]
pub enum Json {
    Bool(bool),
    Int(i64),
    Float(f64),
    Str(String),
    Arr(Vec<Json>),
    Obj(Vec<(String, Json)>),
}

/// Why a value cannot be written as JSON.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JsonRefusal {
    /// NaN and the infinities have no JSON text.
    NonFinite,
}

impl fmt::Display for JsonRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NonFinite => write!(f, "a non-finite float has no JSON text"),
        }
    }
}

impl Json {
    #[must_use]
    pub fn str(s: &str) -> Self {
        Self::Str(s.to_string())
    }

    /// An object from key-value pairs, keeping their order.
    #[must_use]
    pub fn obj<const N: usize>(pairs: [(&str, Json); N]) -> Self {
        Self::Obj(pairs.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
    }

    /// The text of `json.dumps(self, indent=indent)`.
    ///
    /// # Errors
    ///
    /// [`JsonRefusal::NonFinite`] for a NaN or infinite float.
    pub fn render(&self, indent: usize) -> Result<String, JsonRefusal> {
        let mut out = String::new();
        self.write(&mut out, indent, 0)?;
        Ok(out)
    }

    fn write(&self, out: &mut String, indent: usize, depth: usize) -> Result<(), JsonRefusal> {
        let pad = |out: &mut String, d: usize| {
            out.push('\n');
            out.push_str(&" ".repeat(indent * d));
        };
        match self {
            Self::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            Self::Int(i) => out.push_str(&i.to_string()),
            Self::Float(x) => out.push_str(&py_float_repr(*x)?),
            Self::Str(s) => write_ascii_string(out, s),
            Self::Arr(items) if items.is_empty() => out.push_str("[]"),
            Self::Arr(items) => {
                out.push('[');
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    pad(out, depth + 1);
                    item.write(out, indent, depth + 1)?;
                }
                pad(out, depth);
                out.push(']');
            }
            Self::Obj(pairs) if pairs.is_empty() => out.push_str("{}"),
            Self::Obj(pairs) => {
                out.push('{');
                for (i, (k, v)) in pairs.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    pad(out, depth + 1);
                    write_ascii_string(out, k);
                    out.push_str(": ");
                    v.write(out, indent, depth + 1)?;
                }
                pad(out, depth);
                out.push('}');
            }
        }
        Ok(())
    }
}

/// A JSON string with every character outside space..`~` escaped, as `ensure_ascii` does.
fn write_ascii_string(out: &mut String, s: &str) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            ' '..='~' => out.push(c),
            _ => {
                let mut units = [0u16; 2];
                for u in c.encode_utf16(&mut units) {
                    let _ = write!(out, "\\u{u:04x}");
                }
            }
        }
    }
    out.push('"');
}

/// The shortest round-trip text of a float as Python's `repr` writes it: positional for decimal exponents -4 to 15,
/// else `d.ddde±XX`.
fn py_float_repr(x: f64) -> Result<String, JsonRefusal> {
    if !x.is_finite() {
        return Err(JsonRefusal::NonFinite);
    }
    if x == 0.0 {
        return Ok(if x.is_sign_negative() { "-0.0" } else { "0.0" }.to_string());
    }
    let sci = format!("{x:e}");
    let (mantissa, exp) = sci.split_once('e').ok_or(JsonRefusal::NonFinite)?;
    let exp: i32 = exp.parse().map_err(|_| JsonRefusal::NonFinite)?;
    let (sign, mantissa) = mantissa.strip_prefix('-').map_or(("", mantissa), |m| ("-", m));
    let digits: String = mantissa.chars().filter(|c| *c != '.').collect();
    let body = if (-4..16).contains(&exp) {
        if exp >= 0 {
            let int_len = exp as usize + 1;
            if digits.len() <= int_len {
                format!("{digits}{}.0", "0".repeat(int_len - digits.len()))
            } else {
                format!("{}.{}", &digits[..int_len], &digits[int_len..])
            }
        } else {
            format!("0.{}{digits}", "0".repeat((-exp - 1) as usize))
        }
    } else {
        let (first, rest) = digits.split_at(1);
        let frac = if rest.is_empty() {
            String::new()
        } else {
            format!(".{rest}")
        };
        format!("{first}{frac}e{}{:02}", if exp < 0 { '-' } else { '+' }, exp.abs())
    };
    Ok(format!("{sign}{body}"))
}

// ---------------------------------------------------------------------------------------------------------------
// The Lean scanner: block-comment aware line readers, once.
// ---------------------------------------------------------------------------------------------------------------

/// The Lean scanner shared by the axiom gates (and by the census and docs checks that follow them): the lines of a
/// source that begin outside a block comment, and the lines with their comments removed.
pub mod lean_scan {
    /// `(line number, line)` for each line that starts outside a Lean block comment `/- … -/` (block comments
    /// nest; a `--` line comment ends the scan of its line). Prose inside a docstring that begins with the word
    /// `axiom` is not a declaration.
    #[must_use]
    pub fn code_lines(text: &str) -> Vec<(usize, &str)> {
        let mut depth = 0usize;
        let mut out = Vec::new();
        for (idx, line) in text.lines().enumerate() {
            if depth == 0 {
                out.push((idx + 1, line));
            }
            let chars: Vec<char> = line.chars().collect();
            let mut i = 0;
            while i < chars.len() {
                let two = (chars[i], chars.get(i + 1).copied());
                if depth == 0 && two == ('-', Some('-')) {
                    break;
                }
                if two == ('/', Some('-')) {
                    depth += 1;
                    i += 2;
                    continue;
                }
                if two == ('-', Some('/')) && depth > 0 {
                    depth -= 1;
                    i += 2;
                    continue;
                }
                i += 1;
            }
        }
        out
    }

    /// The source lines (split at `\n`) with block comments (a block opened inside a block does not nest) and
    /// line comments removed, so a docstring reading "zero sorry" holds no `sorry` and a commented-out axiom is not
    /// an axiom.
    #[must_use]
    pub fn comment_free_lines(text: &str) -> Vec<String> {
        let mut depth = 0usize;
        text.split('\n')
            .map(|line| {
                let chars: Vec<char> = line.chars().collect();
                let starts = |i: usize, a: char, b: char| chars.get(i) == Some(&a) && chars.get(i + 1) == Some(&b);
                let mut kept = String::new();
                let mut i = 0;
                while i < chars.len() {
                    if depth == 0 && starts(i, '/', '-') {
                        depth += 1;
                        i += 2;
                    } else if depth > 0 && starts(i, '-', '/') {
                        depth -= 1;
                        i += 2;
                    } else if depth > 0 {
                        i += 1;
                    } else if starts(i, '-', '-') {
                        break;
                    } else {
                        kept.push(chars[i]);
                        i += 1;
                    }
                }
                kept
            })
            .collect()
    }
}

// ---------------------------------------------------------------------------------------------------------------
// Four-language parity of formal_parity.json.
// ---------------------------------------------------------------------------------------------------------------

/// One language entry of a statement: a declaration in a file, the reason the language cannot state it, or no entry.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Entry {
    Named { name: String, file: String },
    Absent,
    Missing,
}

/// A refusal of the parity check, each variant naming where.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ParityFault {
    /// The statement has no entry for the language.
    NoEntry { id: String, lang: &'static str },
    /// The entry names a declaration its file does not declare.
    NotDeclared {
        id: String,
        lang: &'static str,
        name: String,
        file: String,
    },
    /// A declaration of a contract module is in no statement.
    OutsideContract { module: String, name: String },
    /// More entries are absent than the ratchet allows.
    AbsentOverBound { absent: usize, max_absent: u64 },
    /// A file the check must read cannot be read (the oracle stops with a traceback here).
    Unreadable { path: String, detail: String },
    /// The parity document does not have the shape the check reads (the oracle stops with a traceback here).
    Malformed { detail: String },
}

impl fmt::Display for ParityFault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NoEntry { id, lang } => {
                write!(f, "{id}: no {lang} entry (name it, or give the reason it is absent)")
            }
            Self::NotDeclared { id, lang, name, file } => {
                write!(f, "{id}: {lang} {name} is not declared in {file}")
            }
            Self::OutsideContract { module, name } => {
                write!(f, "{module}: {name} is in no statement of formal_parity.json")
            }
            Self::AbsentOverBound { absent, max_absent } => {
                write!(f, "{absent} absent entries exceed max_absent {max_absent}")
            }
            Self::Unreadable { path, detail } => write!(f, "{path} cannot be read: {detail}"),
            Self::Malformed { detail } => write!(f, "formal_parity.json is malformed: {detail}"),
        }
    }
}

/// What the parity check measured: the statement count, the absent entries, the bound and the faults.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParityReport {
    pub statements: usize,
    pub absent: usize,
    pub max_absent: u64,
    pub faults: Vec<ParityFault>,
}

impl ParityReport {
    /// The summary line.
    #[must_use]
    pub fn summary(&self) -> String {
        let total = 4 * self.statements;
        format!(
            "formal parity: {} statements, {} of {total} language entries present, {} absent (bound {})",
            self.statements,
            total - self.absent,
            self.absent,
            self.max_absent
        )
    }
}

const LEAN_DECL_HEAD: &str = r"(?m)^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|local\s+|scoped\s+)*(?:theorem|lemma|def|abbrev|structure|inductive|class|instance)\s+(?:[\w.]*\.)?";

/// The pattern that finds a declaration of `short` in a source of `lang`; a name ends where a character outside
/// `[\w']` (or the text) follows.
fn declaration_pattern(lang: &str, short: &str) -> Option<Regex> {
    let n = regex::escape(short);
    let pattern = match lang {
        "lean" => format!("{LEAN_DECL_HEAD}{n}(?:[^\\w']|\\z)"),
        "coq" => format!(
            r"(?m)^\s*(?:Theorem|Lemma|Corollary|Definition|Fixpoint|Record|Inductive|Class)\s+{n}(?:[^\w']|\z)"
        ),
        "agda" => format!(r"(?m)^[ \t]*(?:(?:record|data)\s+{n}(?:\s+[({{][^)}}]*[)}}])*|{n})\s+:"),
        "haskell" => format!(r"(?m)^(?:{n}\s+::|(?:data|newtype|type)\s+{n}\b)"),
        _ => return None,
    };
    Regex::new(&pattern).ok()
}

/// Whether `name` is declared in `text` for `lang`. A Haskell name in double quotes names an entry of a checked list
/// (`("label", value)`).
#[must_use]
pub fn declared(lang: &str, name: &str, text: &str) -> bool {
    let quoted = name.strip_prefix('"').and_then(|rest| rest.strip_suffix('"'));
    if let (true, Some(inner)) = (lang == "haskell", quoted) {
        return Regex::new(&format!(r#"\(\s*"{}"\s*,"#, regex::escape(inner))).is_ok_and(|r| r.is_match(text));
    }
    let short = name.rsplit_once('.').map_or(name, |(_, short)| short);
    declaration_pattern(lang, short).is_some_and(|r| r.is_match(text))
}

pub(crate) fn entry_of(statement: &Value, lang: &str) -> Result<Entry, ParityFault> {
    let malformed = |detail: String| ParityFault::Malformed { detail };
    match statement.get(lang) {
        None | Some(Value::Null) => Ok(Entry::Missing),
        Some(e) if e.get("absent").is_some() => Ok(Entry::Absent),
        Some(e) => {
            let field = |k: &str| {
                e.get(k)
                    .and_then(Value::as_str)
                    .map(str::to_string)
                    .ok_or_else(|| malformed(format!("{lang} entry {e} has no string `{k}`")))
            };
            Ok(Entry::Named {
                name: field("name")?,
                file: field("file")?,
            })
        }
    }
}

/// Check the four-language parity of a parity document. `read` gives the text of a file named relative to the
/// repository root, or the reason it cannot be read.
///
/// # Errors
///
/// [`ParityFault::Malformed`] when the document lacks `statements`, `contract_modules` or `max_absent`.
pub fn check_parity(doc: &Value, read: &dyn Fn(&str) -> Result<String, String>) -> Result<ParityReport, ParityFault> {
    let malformed = |detail: &str| ParityFault::Malformed {
        detail: detail.to_string(),
    };
    let statements = doc
        .get("statements")
        .and_then(Value::as_array)
        .ok_or_else(|| malformed("no `statements` array"))?;
    let modules = doc
        .get("contract_modules")
        .and_then(Value::as_array)
        .ok_or_else(|| malformed("no `contract_modules` array"))?;
    let max_absent = doc
        .get("max_absent")
        .and_then(Value::as_u64)
        .ok_or_else(|| malformed("`max_absent` is not a non-negative integer"))?;
    let mut faults = Vec::new();
    let mut absent = 0usize;
    let mut named: BTreeMap<(&'static str, String), BTreeSet<String>> = BTreeMap::new();
    for st in statements {
        let id = st
            .get("id")
            .and_then(Value::as_str)
            .ok_or_else(|| malformed("a statement has no string `id`"))?;
        for lang in LANGUAGES {
            match entry_of(st, lang) {
                Err(f) => faults.push(f),
                Ok(Entry::Missing) => faults.push(ParityFault::NoEntry {
                    id: id.to_string(),
                    lang,
                }),
                Ok(Entry::Absent) => absent += 1,
                Ok(Entry::Named { name, file }) => {
                    if read(&file).is_ok_and(|text| declared(lang, &name, &text)) {
                        named.entry((lang, file)).or_default().insert(
                            name.rsplit_once('.')
                                .map_or(name.as_str(), |(_, short)| short)
                                .to_string(),
                        );
                    } else {
                        faults.push(ParityFault::NotDeclared {
                            id: id.to_string(),
                            lang,
                            name,
                            file,
                        });
                    }
                }
            }
        }
    }
    let head = Regex::new(&format!("{LEAN_DECL_HEAD}([\\w']+)")).map_err(|e| ParityFault::Malformed {
        detail: format!("the Lean scanner pattern does not compile: {e}"),
    })?;
    for module in modules.iter().filter_map(Value::as_str) {
        match read(module) {
            Err(detail) => faults.push(ParityFault::Unreadable {
                path: module.to_string(),
                detail,
            }),
            Ok(text) => {
                let known = named.get(&("lean", module.to_string()));
                for cap in head.captures_iter(&text) {
                    if !known.is_some_and(|k| k.contains(&cap[1])) {
                        faults.push(ParityFault::OutsideContract {
                            module: module.to_string(),
                            name: cap[1].to_string(),
                        });
                    }
                }
            }
        }
    }
    if absent as u64 > max_absent {
        faults.push(ParityFault::AbsentOverBound { absent, max_absent });
    }
    Ok(ParityReport {
        statements: statements.len(),
        absent,
        max_absent,
        faults,
    })
}

/// A statement of the parity document is complete for `prefix` when its id starts with `prefix` and all four
/// languages name a file. True when some statement is.
#[must_use]
pub fn statement_with_prefix_in_four_languages(doc: &Value, prefix: &str) -> bool {
    doc.get("statements").and_then(Value::as_array).is_some_and(|all| {
        all.iter().any(|s| {
            s.get("id")
                .and_then(Value::as_str)
                .is_some_and(|id| id.starts_with(prefix))
                && LANGUAGES.iter().all(|l| {
                    s.get(*l)
                        .and_then(|e| e.get("file"))
                        .and_then(Value::as_str)
                        .is_some_and(|f| !f.is_empty())
                })
        })
    })
}

/// Python truthiness of a JSON value.
fn truthy(v: &Value) -> bool {
    match v {
        Value::Null => false,
        Value::Bool(b) => *b,
        Value::Number(n) => n.as_f64().is_some_and(|x| x != 0.0),
        Value::String(s) => !s.is_empty(),
        Value::Array(a) => !a.is_empty(),
        Value::Object(o) => !o.is_empty(),
    }
}

/// A line of a constants-cone export is a grounded theorem whose name ends with `suffix`.
#[must_use]
pub fn cone_has_grounded_theorem(rows: &[Value], suffix: &str) -> bool {
    rows.iter().any(|r| {
        r.get("kind").and_then(Value::as_str) == Some("theorem")
            && r.get("grounded").is_some_and(truthy)
            && r.get("name")
                .and_then(Value::as_str)
                .is_some_and(|n| n.ends_with(suffix))
    })
}

/// `doc[key]` is a non-empty array whose every element is an object holding `field`.
#[must_use]
pub fn every_element_has_field(doc: &Value, key: &str, field: &str) -> bool {
    doc.get(key)
        .and_then(Value::as_array)
        .is_some_and(|all| !all.is_empty() && all.iter().all(|e| e.as_object().is_some_and(|o| o.contains_key(field))))
}

// ---------------------------------------------------------------------------------------------------------------
// Directory walks (the file edge).
// ---------------------------------------------------------------------------------------------------------------

/// Every regular file under `root` (symbolic links to directories are not followed), skipping the directories whose
/// name `prune` accepts, sorted by path.
fn walk_files(root: &Path, prune: &dyn Fn(&str) -> bool) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else {
            continue;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            let name = entry.file_name().to_string_lossy().into_owned();
            let Ok(kind) = entry.file_type() else {
                continue;
            };
            if kind.is_dir() {
                if !prune(&name) {
                    stack.push(path);
                }
            } else if kind.is_file() || (kind.is_symlink() && path.is_file()) {
                out.push(path);
            }
        }
    }
    out.sort();
    out
}

/// Every directory under `root` named `name` (not descending into directories `prune` accepts), sorted.
fn find_dirs(root: &Path, name: &str, prune: &dyn Fn(&str) -> bool) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else {
            continue;
        };
        for entry in entries.flatten() {
            let Ok(kind) = entry.file_type() else {
                continue;
            };
            let fname = entry.file_name().to_string_lossy().into_owned();
            if kind.is_dir() && !prune(&fname) {
                if fname == name {
                    out.push(entry.path());
                }
                stack.push(entry.path());
            }
        }
    }
    out.sort();
    out
}

fn read_lossy(path: &Path) -> Option<String> {
    std::fs::read(path)
        .ok()
        .map(|b| String::from_utf8_lossy(&b).into_owned())
}

// ---------------------------------------------------------------------------------------------------------------
// The multi-repository Lean axiom gate with tiers and the census.
// ---------------------------------------------------------------------------------------------------------------

/// The tier of an axiom declaration: the physical root, a cryptographic interface, or unexpected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum AxiomTier {
    Physical,
    Crypto,
    Unexpected,
}

impl AxiomTier {
    #[must_use]
    pub const fn number(self) -> u8 {
        match self {
            Self::Physical => 0,
            Self::Crypto => 1,
            Self::Unexpected => 2,
        }
    }

    #[must_use]
    pub const fn justification(self) -> &'static str {
        match self {
            Self::Physical => "physical root (Landauer / second law)",
            Self::Crypto => "cryptographic hardness / opaque interface",
            Self::Unexpected => "UNEXPECTED — must be theorem or operator-approved Tier-2",
        }
    }
}

/// One axiom declaration found in a Lean root.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AxiomRow {
    pub lean_root: String,
    pub file: String,
    pub line: usize,
    pub name: String,
    pub tier: AxiomTier,
    pub repo: String,
}

/// A refusal of the Lean axiom gate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AxiomFault {
    /// A Lean root that holds LandauerLaw.lean declares the physical axiom: the law is the SecondLaw predicate.
    PhysicalAxiomDeclared { lean_root: String, count: usize },
    /// More than one declaration of the physical root in a Lean root.
    PhysicalAxiomNotUnique { lean_root: String, count: usize },
    /// An axiom of the unexpected tier.
    UnexpectedAxiom { file: String, line: usize, name: String },
    /// The planted synthetic axiom was not detected, or prose was counted as a declaration.
    SyntheticGateBroken { detail: String },
}

impl fmt::Display for AxiomFault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::PhysicalAxiomDeclared { lean_root, count } => write!(
                f,
                "{lean_root}: Tier-0 expected 0 Lean axioms (physicalSecondLaw is SecondLaw predicate in LandauerLaw.lean), got {count}"
            ),
            Self::PhysicalAxiomNotUnique { lean_root, count } => {
                write!(f, "{lean_root}: Tier-0 must be unique, got {count}")
            }
            Self::UnexpectedAxiom { file, line, name } => write!(f, "Tier-2 axiom {file}:{line} {name}"),
            Self::SyntheticGateBroken { detail } => write!(f, "{detail}"),
        }
    }
}

/// The axiom declarations of the Lean files of one root. `files` pairs a path relative to the root with its text.
#[must_use]
pub fn find_axioms(lean_root: &str, files: &[(PathBuf, String)]) -> Vec<AxiomRow> {
    let Ok(axiom) = Regex::new(r"^axiom\s+(\S+)") else {
        return Vec::new();
    };
    let mut rows = Vec::new();
    for (rel, text) in files {
        let crypto = rel.components().any(|c| c.as_os_str() == "Crypto");
        for (line, text_line) in lean_scan::code_lines(text) {
            let Some(cap) = axiom.captures(text_line) else {
                continue;
            };
            let name = cap[1].to_string();
            let tier = if name == "physicalSecondLaw" {
                AxiomTier::Physical
            } else if crypto {
                AxiomTier::Crypto
            } else {
                AxiomTier::Unexpected
            };
            rows.push(AxiomRow {
                lean_root: lean_root.to_string(),
                file: rel.to_string_lossy().into_owned(),
                line,
                name,
                tier,
                repo: String::new(),
            });
        }
    }
    rows
}

/// The refusals of one Lean root. `has_landauer` is whether the root holds `LandauerLaw.lean`.
#[must_use]
pub fn classify_repo(lean_root: &str, has_landauer: bool, axioms: &[AxiomRow]) -> Vec<AxiomFault> {
    let mut faults = Vec::new();
    let physics = axioms.iter().filter(|a| a.tier == AxiomTier::Physical).count();
    if has_landauer && physics != 0 {
        faults.push(AxiomFault::PhysicalAxiomDeclared {
            lean_root: lean_root.to_string(),
            count: physics,
        });
    }
    if physics > 1 {
        faults.push(AxiomFault::PhysicalAxiomNotUnique {
            lean_root: lean_root.to_string(),
            count: physics,
        });
    }
    for a in axioms.iter().filter(|a| a.tier == AxiomTier::Unexpected) {
        faults.push(AxiomFault::UnexpectedAxiom {
            file: a.file.clone(),
            line: a.line,
            name: a.name.clone(),
        });
    }
    faults
}

/// The gate applied to a planted unexpected axiom behind a docstring whose prose begins with the word `axiom`: the
/// planted axiom must be found and the prose must not.
#[must_use]
pub fn synthetic_tier2_gate() -> Option<AxiomFault> {
    let planted =
        "/- Docstring prose:\naxiom / extra force is not a declaration.\n-/\naxiom synthetic_tier2_must_fail : True\n";
    let files = [(PathBuf::from("SyntheticTier2.lean"), planted.to_string())];
    let found = find_axioms("synthetic", &files);
    let faults = classify_repo("synthetic", false, &found);
    if !faults.iter().any(|f| matches!(f, AxiomFault::UnexpectedAxiom { .. })) {
        return Some(AxiomFault::SyntheticGateBroken {
            detail: "synthetic Tier-2 test FAILED to detect planted axiom".to_string(),
        });
    }
    let names: Vec<&str> = found.iter().map(|r| r.name.as_str()).collect();
    if names != ["synthetic_tier2_must_fail"] {
        return Some(AxiomFault::SyntheticGateBroken {
            detail: format!("synthetic test FAILED: docstring prose counted as axiom: {names:?}"),
        });
    }
    None
}

const LEAN_SKIP_DIRS: [&str; 9] = [
    ".lake",
    "node_modules",
    "old",
    "archived",
    "scratch",
    "target",
    ".git",
    "fixtures",
    "packages",
];

/// The Lean roots under `ws/umst` (the UMST fibres), or `ws/Lean` for a standalone checkout.
#[must_use]
pub fn discover_lean_roots(ws: &Path) -> Vec<PathBuf> {
    let search = ws.join("umst");
    if !search.is_dir() {
        let own = ws.join("Lean");
        return if own.is_dir() { vec![own] } else { Vec::new() };
    }
    let prune = |name: &str| LEAN_SKIP_DIRS.contains(&name);
    let mut roots: Vec<PathBuf> = find_dirs(&search, "Lean", &prune)
        .into_iter()
        .filter(|dir| !lean_files(dir).is_empty())
        .collect();
    // ordered by the path text, as the oracle orders its roots (the hyphen sorts before the separator)
    roots.sort_by_key(|r| r.to_string_lossy().into_owned());
    roots
}

/// The `.lean` files of a root other than `lakefile.lean`, outside `.lake`, sorted.
fn lean_files(lean_root: &Path) -> Vec<PathBuf> {
    walk_files(lean_root, &|name| name == ".lake")
        .into_iter()
        .filter(|p| {
            p.extension().and_then(|e| e.to_str()) == Some("lean") && p.file_name() != Some("lakefile.lean".as_ref())
        })
        .collect()
}

/// The workspace root above `start`, resolved by identity: the nearest ancestor that is a git toplevel (holds `.git`),
/// holds `umst.toml`, the self-description, and holds the `umst/` directory of its repositories (each nested repository
/// carries a `umst.toml` and a `.git` of its own and is no workspace). A directory that merely holds `workspace/ops` is no workspace: a
/// scratch directory above a temporary tree can hold one and no crates, which read as 196 absent consumers.
#[must_use]
pub fn workspace_identity_root(start: &Path) -> Option<PathBuf> {
    start
        .ancestors()
        .find(|c| c.join("umst.toml").is_file() && c.join(".git").exists() && c.join("umst").is_dir())
        .map(Path::to_path_buf)
}

/// The monorepo root above `start` by identity ('workspace_identity_root'), else `fallback`.
#[must_use]
pub fn workspace_root(start: &Path, fallback: &Path) -> PathBuf {
    workspace_identity_root(start).unwrap_or_else(|| fallback.to_path_buf())
}

/// What the Lean axiom gate measured.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AxiomCensus {
    pub roots: Vec<String>,
    pub axioms: Vec<AxiomRow>,
    pub faults: Vec<AxiomFault>,
}

/// Scan every root and classify it.
#[must_use]
pub fn census_of_roots(ws: &Path, roots: &[PathBuf]) -> AxiomCensus {
    let mut axioms = Vec::new();
    let mut faults = Vec::new();
    for root in roots {
        let files: Vec<(PathBuf, String)> = lean_files(root)
            .into_iter()
            .filter_map(|p| {
                let rel = p.strip_prefix(root).ok()?.to_path_buf();
                read_lossy(&p).map(|t| (rel, t))
            })
            .collect();
        let shown = root.to_string_lossy().into_owned();
        let mut found = find_axioms(&shown, &files);
        let label = root
            .strip_prefix(ws)
            .map_or_else(|_| shown.clone(), |r| r.to_string_lossy().into_owned());
        for a in &mut found {
            a.repo.clone_from(&label);
        }
        let has_landauer = files
            .iter()
            .any(|(rel, _)| rel.file_name() == Some("LandauerLaw.lean".as_ref()));
        faults.extend(classify_repo(&shown, has_landauer, &found));
        axioms.extend(found);
    }
    AxiomCensus {
        roots: roots.iter().map(|r| r.to_string_lossy().into_owned()).collect(),
        axioms,
        faults,
    }
}

/// The census document `U1_AXIOM_CENSUS.json`, with the wall time given by the caller.
#[must_use]
pub fn census_document(ws: &Path, census: &AxiomCensus, observed_at_wall: &str) -> Json {
    let count = |t: AxiomTier| census.axioms.iter().filter(|a| a.tier == t).count() as i64;
    Json::obj([
        ("schema", Json::str("u1_axiom_census_v1")),
        ("observed_at_wall", Json::str(observed_at_wall)),
        ("workspace_root", Json::Str(ws.to_string_lossy().into_owned())),
        (
            "lean_roots",
            Json::Arr(census.roots.iter().map(|r| Json::Str(r.clone())).collect()),
        ),
        ("axiom_count", Json::Int(census.axioms.len() as i64)),
        (
            "tier_counts",
            Json::obj([
                ("0", Json::Int(count(AxiomTier::Physical))),
                ("1", Json::Int(count(AxiomTier::Crypto))),
                ("2", Json::Int(count(AxiomTier::Unexpected))),
            ]),
        ),
        (
            "axioms",
            Json::Arr(
                census
                    .axioms
                    .iter()
                    .map(|a| {
                        Json::obj([
                            ("repo_lean_root", Json::Str(a.lean_root.clone())),
                            ("file", Json::Str(a.file.clone())),
                            ("line", Json::Int(a.line as i64)),
                            ("name", Json::Str(a.name.clone())),
                            ("tier", Json::Int(i64::from(a.tier.number()))),
                            ("justification", Json::str(a.tier.justification())),
                            ("repo", Json::Str(a.repo.clone())),
                        ])
                    })
                    .collect(),
            ),
        ),
    ])
}

// ---------------------------------------------------------------------------------------------------------------
// The axiom floor: exactly one `axiom` keyword across every repository.
// ---------------------------------------------------------------------------------------------------------------

const PHYSICAL_AXIOM: &str = "physicalSecondLaw";
const CANONICAL_HOME: &str = "umst/umst-formal/Lean/LandauerLaw.lean";
const FLOOR_SKIP_PARTS: [&str; 5] = [".lake", ".git", "target", "node_modules", "_build"];

/// One axiom declaration found by the floor scan.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct FloorAxiom {
    pub file: String,
    pub line: usize,
    pub name: String,
}

/// A breach of the axiom floor.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FloorFault {
    CanonicalAbsent,
    CanonicalRepeated(usize),
    Duplicate(usize),
    NonPhysical(usize),
}

/// The axiom declarations in the (path, text) pairs, comments removed.
#[must_use]
pub fn floor_scan(files: &[(String, String)]) -> Vec<FloorAxiom> {
    let Ok(axiom) = Regex::new(r"^\s*axiom\s+([A-Za-z_][A-Za-z0-9_'!?]*)") else {
        return Vec::new();
    };
    let mut found: Vec<FloorAxiom> = files
        .iter()
        .flat_map(|(rel, text)| {
            lean_scan::comment_free_lines(text)
                .into_iter()
                .enumerate()
                .filter_map(|(i, line)| {
                    axiom.captures(&line).map(|c| FloorAxiom {
                        file: rel.clone(),
                        line: i + 1,
                        name: c[1].to_string(),
                    })
                })
                .collect::<Vec<_>>()
        })
        .collect();
    found.sort_by(|a, b| (&a.file, a.line).cmp(&(&b.file, b.line)));
    found
}

/// The canonical declarations, duplicates of the physical axiom and the non-physical declarations.
#[must_use]
pub fn floor_classify(found: &[FloorAxiom]) -> (Vec<FloorAxiom>, Vec<FloorAxiom>, Vec<FloorAxiom>) {
    let mut canonical = Vec::new();
    let mut duplicates = Vec::new();
    let mut offenders = Vec::new();
    for a in found {
        if a.name != PHYSICAL_AXIOM {
            offenders.push(a.clone());
        } else if a.file == CANONICAL_HOME {
            canonical.push(a.clone());
        } else {
            duplicates.push(a.clone());
        }
    }
    (canonical, duplicates, offenders)
}

/// The floor report text and the faults, in the oracle's wording.
#[must_use]
pub fn floor_report(root: &str, found: &[FloorAxiom], allow_vendored: bool) -> (String, Vec<FloorFault>) {
    let (canonical, duplicates, offenders) = floor_classify(found);
    let mut faults = Vec::new();
    let mut text = String::new();
    let _ = writeln!(text, "axiom floor — {} axiom declaration(s) across {root}", found.len());
    let _ = writeln!(text, "  permitted   : {PHYSICAL_AXIOM} in {CANONICAL_HOME}");
    match canonical.len() {
        1 => text.push_str("  canonical   : present\n"),
        0 => {
            let _ = writeln!(text, "  FAIL        : {PHYSICAL_AXIOM} absent from {CANONICAL_HOME}");
            faults.push(FloorFault::CanonicalAbsent);
        }
        n => {
            let _ = writeln!(text, "  FAIL        : {n} declarations in the canonical file");
            faults.push(FloorFault::CanonicalRepeated(n));
        }
    }
    if !duplicates.is_empty() {
        let verb = if allow_vendored { "warn" } else { "FAIL" };
        let _ = writeln!(
            text,
            "  {verb}        : {} duplicate declaration(s) of {PHYSICAL_AXIOM}",
            duplicates.len()
        );
        for a in &duplicates {
            let _ = writeln!(text, "      {}:{}", a.file, a.line);
        }
        text.push_str("      import the canonical declaration; a vendored copy is a second axiom\n");
        if !allow_vendored {
            faults.push(FloorFault::Duplicate(duplicates.len()));
        }
    }
    if !offenders.is_empty() {
        let _ = writeln!(
            text,
            "  FAIL        : {} non-physical axiom declaration(s)",
            offenders.len()
        );
        let mut by_file: BTreeMap<&str, Vec<&FloorAxiom>> = BTreeMap::new();
        for a in &offenders {
            by_file.entry(a.file.as_str()).or_default().push(a);
        }
        for (file, items) in &by_file {
            let names: Vec<&str> = items.iter().map(|i| i.name.as_str()).collect();
            let _ = writeln!(text, "      {:3}  {file}  [{}]", items.len(), names.join(", "));
        }
        text.push('\n');
        text.push_str(
            "      Each of these is an opaque carrier, a hardness assumption or a\n      constitutive law. None is derivable from the second law, so none\n      may use the axiom keyword. Make it a structure field and discharge\n      it where the instance is constructed.\n",
        );
        faults.push(FloorFault::NonPhysical(offenders.len()));
    }
    text.push('\n');
    text.push_str(if faults.is_empty() {
        "PASS: axiom floor holds — the canonical home declares physicalSecondLaw once and no other file declares it or any other axiom\n"
    } else {
        "FAIL: axiom floor breached\n"
    });
    (text, faults)
}

/// The JSON report of the floor scan.
#[must_use]
pub fn floor_json(found: &[FloorAxiom]) -> Json {
    let (canonical, duplicates, offenders) = floor_classify(found);
    let rows = |v: &[FloorAxiom]| {
        Json::Arr(
            v.iter()
                .map(|a| {
                    Json::obj([
                        ("file", Json::Str(a.file.clone())),
                        ("line", Json::Int(a.line as i64)),
                        ("name", Json::Str(a.name.clone())),
                    ])
                })
                .collect(),
        )
    };
    Json::obj([
        ("schema", Json::str("axiom_floor_v1")),
        ("permitted_axiom", Json::str(PHYSICAL_AXIOM)),
        ("canonical_home", Json::str(CANONICAL_HOME)),
        ("total_axiom_declarations", Json::Int(found.len() as i64)),
        ("canonical", rows(&canonical)),
        ("duplicate_physical", rows(&duplicates)),
        ("non_physical", rows(&offenders)),
    ])
}

/// The Lean files under `root` (resolved against `base`) the floor scans, as (path relative to `root`, text). A
/// directory is skipped when its path (as the walk spells it, `root` joined with the components) contains one of the
/// skip parts.
#[must_use]
pub fn floor_files(root: &str, base: &Path) -> Vec<(String, String)> {
    let mut out = Vec::new();
    let mut stack = vec![root.to_string()];
    while let Some(dirpath) = stack.pop() {
        if FLOOR_SKIP_PARTS.iter().any(|p| dirpath.contains(p)) {
            continue;
        }
        let Ok(entries) = std::fs::read_dir(base.join(&dirpath)) else {
            continue;
        };
        for entry in entries.flatten() {
            let name = entry.file_name().to_string_lossy().into_owned();
            let Ok(kind) = entry.file_type() else {
                continue;
            };
            let joined = if dirpath.ends_with('/') {
                format!("{dirpath}{name}")
            } else {
                format!("{dirpath}/{name}")
            };
            if kind.is_dir() {
                stack.push(joined);
            } else if name.ends_with(".lean") {
                let rel = Path::new(&joined)
                    .strip_prefix(root)
                    .map_or_else(|_| joined.clone(), |r| r.to_string_lossy().into_owned());
                if let Some(text) = read_lossy(&base.join(&joined)) {
                    out.push((rel, text));
                }
            }
        }
    }
    out
}

// ---------------------------------------------------------------------------------------------------------------
// The coordination-cost witness grid.
// ---------------------------------------------------------------------------------------------------------------

/// Why the Boltzmann constant cannot be formed from the constants table.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConstantRefusal {
    /// The table has no row with the id.
    RowAbsent { id: String },
    /// The exact numerator or denominator of the row is not a decimal integer of the expected shape.
    ExactValueMalformed {
        id: String,
        field: &'static str,
        text: String,
    },
    /// The row's float is not the nearest `f64` to its exact rational.
    FloatDisagrees { id: String },
}

impl fmt::Display for ConstantRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::RowAbsent { id } => write!(f, "the constants table has no row {id}"),
            Self::ExactValueMalformed { id, field, text } => {
                write!(f, "the constants row {id} has a malformed exact {field}: {text:?}")
            }
            Self::FloatDisagrees { id } => {
                write!(
                    f,
                    "the constants row {id} holds a float that is not the nearest to its exact value"
                )
            }
        }
    }
}

/// k_B of the 2019 SI from the umst-constants table (the proof-to-runtime chain): the exact rational
/// `numerator / 10^decimal_exponent` and the nearest `f64`, which the row states and this type checks.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct BoltzmannConstant {
    pub numerator: u128,
    pub decimal_exponent: u32,
    pub float: f64,
}

/// The id of the Boltzmann row of the constants table.
const BOLTZMANN_ROW_ID: &str = "boltzmann";

/// Form k_B from the rows of a constants table.
///
/// # Errors
///
/// A [`ConstantRefusal`] naming the row when it is absent, when its exact value is not a decimal integer over a
/// power of ten, or when its float is not the nearest `f64` to that exact value.
pub fn boltzmann_from_rows(rows: &[umst_constants::Row]) -> Result<BoltzmannConstant, ConstantRefusal> {
    let id = BOLTZMANN_ROW_ID.to_string();
    let row = rows
        .iter()
        .find(|r| r.id == BOLTZMANN_ROW_ID)
        .ok_or_else(|| ConstantRefusal::RowAbsent { id: id.clone() })?;
    let malformed = |field: &'static str, text: &str| ConstantRefusal::ExactValueMalformed {
        id: id.clone(),
        field,
        text: text.to_string(),
    };
    let numerator: u128 = row
        .exact_num
        .parse()
        .map_err(|_| malformed("numerator", row.exact_num))?;
    let zeros = row
        .exact_den
        .strip_prefix('1')
        .filter(|z| z.bytes().all(|b| b == b'0'))
        .ok_or_else(|| malformed("denominator", row.exact_den))?;
    let decimal_exponent = u32::try_from(zeros.len()).map_err(|_| malformed("denominator", row.exact_den))?;
    let nearest: f64 = format!("{numerator}e-{decimal_exponent}")
        .parse()
        .map_err(|_| malformed("numerator", row.exact_num))?;
    if nearest != row.value {
        return Err(ConstantRefusal::FloatDisagrees { id });
    }
    Ok(BoltzmannConstant {
        numerator,
        decimal_exponent,
        float: row.value,
    })
}

/// k_B from the umst-constants table.
///
/// # Errors
///
/// As [`boltzmann_from_rows`].
pub fn boltzmann() -> Result<BoltzmannConstant, ConstantRefusal> {
    boltzmann_from_rows(umst_constants::ROWS)
}

/// (h_a, h_b, mi_bits, temperature_k): the first round of the physical-MI grid.
const PHYSICAL_MI_FIXTURES_R1: [(f64, f64, f64, f64); 5] = [
    (4.0, 4.0, 0.0, 300.0),
    (4.0, 4.0, 0.5, 300.0),
    (8.0, 6.0, 2.0, 300.0),
    (1.0, 1.0, 1.0, 300.0),
    (4.0, 4.0, 1.0, 400.0),
];

/// The second round: temperature scaling and intermediate mutual information.
const PHYSICAL_MI_FIXTURES_R2: [(f64, f64, f64, f64); 5] = [
    (2.0, 2.0, 0.25, 273.15),
    (4.0, 4.0, 0.0, 500.0),
    (6.0, 6.0, 1.5, 77.0),
    (3.0, 3.0, 0.75, 300.0),
    (2.0, 2.0, 2.0, 400.0),
];

/// `k_B · T · ln 2 · I` for the information `mi_bits` at `temperature_k`, in the oracle's evaluation order.
///
/// # Errors
///
/// [`ConstantRefusal`] when k_B cannot be formed from the constants table.
pub fn coordination_saving_joules(mi_bits: f64, temperature_k: f64) -> Result<f64, ConstantRefusal> {
    Ok(boltzmann()?.float * temperature_k * std::f64::consts::LN_2 * mi_bits)
}

fn soundness_row(pairs: [(&str, Json); 7]) -> Json {
    Json::obj(pairs)
}

/// The witness grid document of the oracle.
///
/// # Errors
///
/// [`ConstantRefusal`] when k_B cannot be formed from the constants table.
pub fn witness_grid_document() -> Result<Json, ConstantRefusal> {
    let k_b = boltzmann()?;
    let rows: Vec<Json> = PHYSICAL_MI_FIXTURES_R1
        .iter()
        .chain(PHYSICAL_MI_FIXTURES_R2.iter())
        .map(|&(h_a, h_b, mi_bits, temperature_k)| {
            Ok(Json::obj([
                ("h_a", Json::Float(h_a)),
                ("h_b", Json::Float(h_b)),
                ("mi_bits", Json::Float(mi_bits)),
                ("temperature_k", Json::Float(temperature_k)),
                (
                    "coordination_saving_joules",
                    Json::Float(coordination_saving_joules(mi_bits, temperature_k)?),
                ),
            ]))
        })
        .collect::<Result<_, ConstantRefusal>>()?;
    let total = rows.len() as i64;
    Ok(Json::obj([
        ("schema_version", Json::str("lean_bridge_coordination_cost_v1")),
        ("round", Json::Int(2)),
        ("tier", Json::str("witnessed-not-proved")),
        ("expected_proved_count", Json::Int(0)),
        (
            "lean_anchor",
            Json::str("UMST.CoordinationCost.coordinationSavingJoules"),
        ),
        ("rust_anchor", Json::str("umst_arcs::coordination_saving_joules")),
        (
            "fixture_rounds",
            Json::obj([
                ("r1_rows", Json::Int(PHYSICAL_MI_FIXTURES_R1.len() as i64)),
                ("r2_rows", Json::Int(PHYSICAL_MI_FIXTURES_R2.len() as i64)),
                ("total_rows", Json::Int(total)),
            ]),
        ),
        (
            "soundness_table",
            Json::Arr(vec![
                soundness_row([
                    ("id", Json::str("n2_global_eq_pairwise")),
                    ("n_agents", Json::Int(2)),
                    ("verdict", Json::str("equivalent_at_n2")),
                    (
                        "lean_anchor",
                        Json::str("UMST.CoordinationCost.coordinationSavingGlobal_eq_pairwise"),
                    ),
                    ("rust_anchor", Json::str("umst_arcs::coordination_saving_global_joules")),
                    ("tier", Json::str("witnessed-not-proved")),
                    (
                        "note",
                        Json::str("At n=2, global floor reduces to pairwise SSOT on declared MI scalar."),
                    ),
                ]),
                soundness_row([
                    ("id", Json::str("n_ary_not_pairwise_sum")),
                    ("n_agents", Json::Int(3)),
                    ("verdict", Json::str("non_equivalent")),
                    ("lean_anchor", Json::str("UMST.CoordinationCost.multiInformationBits")),
                    ("rust_anchor", Json::str("umst_arcs::multi_information_bits")),
                    ("tier", Json::str("documented_only")),
                    (
                        "note",
                        Json::str("Total correlation I_n ≠ sum of pairwise MI — floor projections differ."),
                    ),
                ]),
            ]),
        ),
        (
            "si_constants",
            Json::obj([
                (
                    "k_boltzmann_si_rational",
                    Json::Str(format!("{}/10^{}", k_b.numerator, k_b.decimal_exponent)),
                ),
                ("k_boltzmann_si_float", Json::Float(k_b.float)),
                ("ln_2_source", Json::str("math.log(2) — Lean Mathlib Real.log 2")),
            ]),
        ),
        (
            "non_claims",
            Json::Arr(vec![
                Json::str("42 Lean theorems ≠ runtime Proved"),
                Json::str("fixture GREEN ≠ cert Proved"),
                Json::str("Landauer floor ≠ wall-clock energy"),
            ]),
        ),
        ("rows", Json::Arr(rows)),
    ]))
}

// ---------------------------------------------------------------------------------------------------------------
// Mechanised `lean://` anchors against the pinned catalogs.
// ---------------------------------------------------------------------------------------------------------------

/// A `lean://` anchor found in a source: where, the repository, the module path and the declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Anchor {
    pub path: PathBuf,
    pub repo: String,
    pub module: String,
    pub decl: String,
}

/// A refusal of the anchor resolver.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AnchorFault {
    CatalogMissing {
        path: PathBuf,
        repo: String,
    },
    ModuleAbsent {
        path: PathBuf,
        module: String,
        repo: String,
    },
    DeclarationAbsent {
        path: PathBuf,
        decl: String,
        repo: String,
    },
    CatalogUnreadable {
        path: PathBuf,
        detail: String,
    },
    /// A catalog entry that names neither a path nor a module.
    CatalogEntryUnnamed {
        entry: usize,
    },
    /// A catalog entry key that is present and is not text.
    CatalogKeyNotText {
        entry: usize,
        key: &'static str,
    },
}

impl fmt::Display for AnchorFault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CatalogMissing { path, repo } => write!(f, "{}: catalog missing for repo {repo}", path.display()),
            Self::ModuleAbsent { path, module, repo } => {
                write!(f, "{}: module {module} not in {repo} catalog", path.display())
            }
            Self::DeclarationAbsent { path, decl, repo } => {
                write!(f, "{}: decl {decl} not in {repo} catalog", path.display())
            }
            Self::CatalogUnreadable { path, detail } => write!(f, "{}: catalog unreadable: {detail}", path.display()),
            Self::CatalogEntryUnnamed { entry } => write!(f, "catalog entry {entry} names neither a path nor a module"),
            Self::CatalogKeyNotText { entry, key } => write!(f, "catalog entry {entry}: `{key}` is not text"),
        }
    }
}

/// The text value of a catalog entry key: absent is `None`, text is `Some`, anything else is a typed refusal.
fn entry_text<'a>(entry: &'a Value, index: usize, key: &'static str) -> Result<Option<&'a str>, AnchorFault> {
    match entry.get(key) {
        None | Some(Value::Null) => Ok(None),
        Some(Value::String(text)) => Ok(Some(text.as_str())),
        Some(_) => Err(AnchorFault::CatalogKeyNotText { entry: index, key }),
    }
}

/// The modules and declarations a catalog JSON indexes.
///
/// # Errors
///
/// [`AnchorFault::CatalogKeyNotText`] for a path or module that is not text and [`AnchorFault::CatalogEntryUnnamed`]
/// for an entry that names neither (the oracle reads both as the empty string and skips the entry).
pub fn catalog_index(doc: &Value) -> Result<(BTreeSet<String>, BTreeSet<String>), AnchorFault> {
    let mut modules = BTreeSet::new();
    let mut decls = BTreeSet::new();
    let entries = doc
        .get("modules")
        .or_else(|| doc.get("entries"))
        .and_then(Value::as_array);
    for (index, entry) in entries.into_iter().flatten().enumerate() {
        let path = entry_text(entry, index, "path")?.filter(|p| !p.is_empty());
        let module = entry_text(entry, index, "module")?.filter(|m| !m.is_empty());
        if path.is_none() && module.is_none() {
            return Err(AnchorFault::CatalogEntryUnnamed { entry: index });
        }
        if let Some(mod_path) = path {
            modules.insert(mod_path.to_string());
            if let Some(stem) = Path::new(mod_path).file_stem().and_then(|s| s.to_str()) {
                modules.insert(stem.to_string());
            }
        }
        if let Some(module_name) = module {
            modules.insert(format!("{module_name}.lean"));
            modules.insert(module_name.to_string());
        }
        for names in entry
            .get("declarations")
            .and_then(Value::as_object)
            .into_iter()
            .flat_map(|o| o.values())
        {
            decls.extend(
                names
                    .as_array()
                    .into_iter()
                    .flatten()
                    .filter_map(Value::as_str)
                    .map(str::to_string),
            );
        }
    }
    Ok((modules, decls))
}

/// The mechanised anchors of a Rust source: a `/// formal_anchor: lean://repo/Lean/Module#Decl` line followed by a
/// `/// formal_status: Mechanised` line.
#[must_use]
pub fn mechanised_anchors(path: &Path, text: &str) -> Vec<Anchor> {
    let (Ok(uri), Ok(status)) = (
        Regex::new(r"^///\s*formal_anchor:\s*lean://(?P<repo>[^/]+)/Lean/(?P<module>[^#]+)#(?P<decl>.+)$"),
        Regex::new(r"^///\s*formal_status:\s*Mechanised\s*$"),
    ) else {
        return Vec::new();
    };
    let lines: Vec<&str> = text.lines().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < lines.len() {
        if let (Some(m), Some(next)) = (uri.captures(lines[i].trim()), lines.get(i + 1)) {
            if status.is_match(next.trim()) {
                out.push(Anchor {
                    path: path.to_path_buf(),
                    repo: m["repo"].to_string(),
                    module: m["module"].to_string(),
                    decl: m["decl"].to_string(),
                });
                i += 2;
                continue;
            }
        }
        i += 1;
    }
    out
}

/// The `lean://` anchors of a TOML or JSON calibration bundle (machine-readable ones only).
#[must_use]
pub fn profile_anchors(path: &Path, text: &str) -> Vec<Anchor> {
    let Ok(uri) = Regex::new(r#"lean://(?P<repo>[^/]+)/Lean/(?P<module>[A-Za-z0-9_./]+\.lean)#(?P<decl>[^"'\s`,]+)"#)
    else {
        return Vec::new();
    };
    text.lines()
        .flat_map(|line| uri.captures_iter(line).collect::<Vec<_>>())
        .filter_map(|m| {
            let module = m["module"].to_string();
            let decl = m["decl"].trim_end_matches('`').to_string();
            if module.contains("...") || module.contains('<') || decl.contains('<') {
                return None;
            }
            Some(Anchor {
                path: path.to_path_buf(),
                repo: m["repo"].to_string(),
                module,
                decl,
            })
        })
        .collect()
}

/// The result of resolving anchors: the number checked, the faults and the warnings.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AnchorReport {
    pub checked: usize,
    pub faults: Vec<AnchorFault>,
    pub warnings: Vec<String>,
}

/// Resolve anchors against the catalogs (`repo` to its modules and declarations; an empty index is a missing one).
#[must_use]
pub fn resolve_anchors(
    anchors: &[Anchor],
    catalogs: &BTreeMap<String, (BTreeSet<String>, BTreeSet<String>)>,
) -> AnchorReport {
    let mut seen = BTreeSet::new();
    let mut report = AnchorReport {
        checked: 0,
        faults: Vec::new(),
        warnings: Vec::new(),
    };
    for a in anchors {
        if !seen.insert((a.repo.clone(), a.module.clone(), a.decl.clone())) {
            continue;
        }
        let Some((modules, decls)) = catalogs.get(&a.repo).filter(|(m, d)| !m.is_empty() || !d.is_empty()) else {
            report.faults.push(AnchorFault::CatalogMissing {
                path: a.path.clone(),
                repo: a.repo.clone(),
            });
            continue;
        };
        report.checked += 1;
        let module_ok = modules.contains(&a.module) || modules.contains(&format!("Lean/{}", a.module));
        if !module_ok {
            report.faults.push(AnchorFault::ModuleAbsent {
                path: a.path.clone(),
                module: a.module.clone(),
                repo: a.repo.clone(),
            });
        }
        if !decls.contains(&a.decl) {
            if module_ok {
                report.warnings.push(format!(
                    "WARN: {}: decl `{}` not indexed in {} catalog (module present; export may omit def names)",
                    a.path.display(),
                    a.decl,
                    a.repo
                ));
            } else {
                report.faults.push(AnchorFault::DeclarationAbsent {
                    path: a.path.clone(),
                    decl: a.decl.clone(),
                    repo: a.repo.clone(),
                });
            }
        }
    }
    report
}

// ---------------------------------------------------------------------------------------------------------------
// The workflow step extracts of formal_preflight.sh.
// ---------------------------------------------------------------------------------------------------------------

/// The `cargo` steps a workflow declares with their working directory: `(directory, command)` pairs, each pair once,
/// in file and line order.
#[must_use]
pub fn cargo_steps(workflows: &[String]) -> Vec<(String, String)> {
    let (Ok(wd_re), Ok(run_re), Ok(reset_re)) = (
        Regex::new(r"^\s*-?\s*working-directory:\s*(\S+)"),
        Regex::new(r"^\s*-?\s*run:\s*(cargo\s.*\S)\s*$"),
        Regex::new(r"^\s*-\s*(name|uses):"),
    ) else {
        return Vec::new();
    };
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for text in workflows {
        let mut wd: Option<String> = None;
        for line in text.lines() {
            if let Some(m) = wd_re.captures(line) {
                wd = Some(m[1].to_string());
                continue;
            }
            if let (Some(m), Some(dir)) = (run_re.captures(line), wd.as_ref()) {
                let step = (dir.clone(), m[1].to_string());
                if seen.insert(step.clone()) {
                    out.push(step);
                }
            }
            if reset_re.is_match(line) {
                wd = None;
            }
        }
    }
    out
}

/// The `markdownlint` steps a workflow declares, each flattened to one line.
#[must_use]
pub fn docs_lint_steps(workflows: &[String]) -> Vec<String> {
    let Ok(run_re) = Regex::new(r"^(\s*)-?\s*run:\s*(.*)$") else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for text in workflows {
        let lines: Vec<&str> = text.lines().collect();
        let mut i = 0;
        while i < lines.len() {
            let Some(m) = run_re.captures(lines[i]) else {
                i += 1;
                continue;
            };
            let indent = m[1].chars().count();
            let head = m[2].trim();
            let script;
            if ["|", ">", "|-", ">-"].contains(&head) {
                let mut body = Vec::new();
                i += 1;
                while i < lines.len()
                    && (lines[i].trim().is_empty()
                        || lines[i].chars().count() - lines[i].trim_start().chars().count() > indent)
                {
                    body.push(lines[i].trim());
                    i += 1;
                }
                script = body
                    .into_iter()
                    .filter(|b| !b.is_empty())
                    .collect::<Vec<_>>()
                    .join("\n");
            } else {
                script = head.to_string();
                i += 1;
            }
            if script.split_whitespace().next() == Some("markdownlint") {
                out.push(script.replace("\\\n", " ").replace('\n', " "));
            }
        }
    }
    out
}

// ---------------------------------------------------------------------------------------------------------------
// The command line: arguments to output, the only place that reads files or the clock.
// ---------------------------------------------------------------------------------------------------------------

/// What a command prints and its exit code.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CommandOutput {
    pub code: i32,
    pub stdout: String,
    pub stderr: String,
}

/// A refusal to run a command.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CommandRefusal {
    /// The arguments do not form a command.
    Usage(String),
    /// A file the command reads or writes failed.
    Io { path: String, detail: String },
    /// A document the command reads is not JSON.
    NotJson { path: String, detail: String },
    /// A catalog the command reads has an entry the resolver cannot index.
    Catalog { path: String, detail: String },
    /// A constant the command needs cannot be formed from the constants table.
    Constant(String),
    /// The liquid step refused.
    Liquid(liquid::LiquidRefusal),
    /// The formal repository at `root` declares no `path` in its committed `umst.toml`, so its name is unknown: the
    /// name a law table keys its entries by is never read from the directory a checkout happens to sit in.
    RepoIdentityUndeclared { root: String },
    /// `--write-debt` records the commit its debt list is generated from; a tree whose HEAD does not read (no git
    /// repository, no commit) is refused and nothing is written, never recorded with git's error as the commit.
    HeadUnreadable { root: String, detail: String },
    /// `--worklist` and `--cell-status` do not pair or do not read ([`absent_cell::AbsentCellRefusal`]).
    AbsentCell(absent_cell::AbsentCellRefusal),
}

impl fmt::Display for CommandRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Usage(d) => write!(f, "usage: {d}"),
            Self::Io { path, detail } => write!(f, "{path}: {detail}"),
            Self::NotJson { path, detail } => write!(f, "{path}: not JSON: {detail}"),
            Self::Catalog { path, detail } => write!(f, "{path}: catalog entry refused: {detail}"),
            Self::Constant(detail) => write!(f, "{detail}"),
            Self::Liquid(r) => write!(f, "{r}"),
            Self::RepoIdentityUndeclared { root } => {
                write!(f, "RepoIdentityUndeclared: {root} has no umst.toml declaring its path")
            }
            Self::HeadUnreadable { root, detail } => {
                write!(f, "HeadUnreadable: {root}: the debt list's generated_from does not read: {detail}")
            }
            Self::AbsentCell(r) => write!(f, "{r}"),
        }
    }
}

impl CommandOutput {
    fn ok(stdout: String) -> Self {
        Self {
            code: 0,
            stdout,
            stderr: String::new(),
        }
    }

    fn refused(r: &CommandRefusal) -> Self {
        Self {
            code: 2,
            stdout: String::new(),
            stderr: format!("formal-parity: {r}\n"),
        }
    }
}

const USAGE: &str = "formal-parity [PATH] [--summary] [--require ID...] | statement-parity --prefix P [PATH] | cone-grounded FILE --theorem-suffix S | json-field-all FILE KEY FIELD | lean-axioms [--skip-synthetic] [--census-dir DIR] | axiom-floor [--root R] [--json OUT] [--allow-vendored] | witness-grid [--write PATH] | anchor-resolve [--workspace DIR] | cargo-steps [DIR] | docs-lint-steps [DIR] | coverage [--root DIR] [--json OUT] [--diff BASE] [--require-clean PATH...] [--worklist FILE --cell-status DIR...] [--write-debt [--rebaseline KIND --ucrs-seq N]] [--consumers-from CENSUS] [--write-rows] [--workspace DIR] | liquid-check [--root DIR] [--write | --require-ledger] | vacuity FILE... | bind-check [--manifest PATH...] [--workspace DIR] [--json]";

fn read_json(path: &Path) -> Result<Value, CommandRefusal> {
    let text = std::fs::read_to_string(path).map_err(|e| CommandRefusal::Io {
        path: path.display().to_string(),
        detail: e.to_string(),
    })?;
    serde_json::from_str(&text).map_err(|e| CommandRefusal::NotJson {
        path: path.display().to_string(),
        detail: e.to_string(),
    })
}

/// Every value following an occurrence of the repeatable `flag` in `args`, in order, and `args` without the pairs.
fn take_repeated(args: &[String], flag: &str) -> Result<(Vec<String>, Vec<String>), CommandRefusal> {
    let mut rest = Vec::new();
    let mut values = Vec::new();
    let mut it = args.iter();
    while let Some(a) = it.next() {
        if a == flag {
            values.push(
                it.next()
                    .ok_or_else(|| CommandRefusal::Usage(format!("{flag} needs a value; {USAGE}")))?
                    .clone(),
            );
        } else {
            rest.push(a.clone());
        }
    }
    Ok((values, rest))
}

/// The value following `flag` in `args`, and `args` without the pair.
fn take_flag(args: &[String], flag: &str) -> Result<(Option<String>, Vec<String>), CommandRefusal> {
    let mut rest = Vec::new();
    let mut value = None;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        if a == flag {
            value = Some(
                it.next()
                    .ok_or_else(|| CommandRefusal::Usage(format!("{flag} needs a value; {USAGE}")))?
                    .clone(),
            );
        } else {
            rest.push(a.clone());
        }
    }
    Ok((value, rest))
}

/// The ids following `flag` up to the next flag, and `args` without the flag and its ids. `Err` when the flag has
/// no id.
fn take_list(args: &[String], flag: &str) -> Result<(Option<Vec<String>>, Vec<String>), CommandRefusal> {
    let Some(at) = args.iter().position(|a| a == flag) else {
        return Ok((None, args.to_vec()));
    };
    let ids: Vec<String> = args[at + 1..]
        .iter()
        .take_while(|a| !a.starts_with("--"))
        .cloned()
        .collect();
    if ids.is_empty() {
        return Err(CommandRefusal::Usage(format!(
            "{flag} needs at least one row id; {USAGE}"
        )));
    }
    let rest = args[..at]
        .iter()
        .chain(args[at + 1 + ids.len()..].iter())
        .cloned()
        .collect();
    Ok((Some(ids), rest))
}

fn take_switch(args: &[String], flag: &str) -> (bool, Vec<String>) {
    (
        args.iter().any(|a| a == flag),
        args.iter().filter(|a| *a != flag).cloned().collect(),
    )
}

fn parity_path(positional: &[String], cwd: &Path) -> PathBuf {
    positional
        .first()
        .map_or_else(|| formal_root().join("formal_parity.json"), |p| cwd.join(p))
}

fn run_parity(args: &[String], cwd: &Path) -> Result<CommandOutput, CommandRefusal> {
    let (required, args) = take_list(args, "--require")?;
    let (summary, positional) = take_switch(&args, "--summary");
    let path = parity_path(&positional, cwd);
    let doc = read_json(&path)?;
    let root = path.parent().map_or_else(|| cwd.to_path_buf(), Path::to_path_buf);
    let reader = |rel: &str| std::fs::read_to_string(root.join(rel)).map_err(|e| e.to_string());
    match check_parity(&doc, &reader) {
        Err(fault) => Ok(CommandOutput {
            code: 1,
            stdout: String::new(),
            stderr: format!("FAIL: {fault}\n"),
        }),
        Ok(report) => {
            let mut stdout = String::new();
            if summary || report.faults.is_empty() {
                stdout = format!("{}\n", report.summary());
            }
            let missing = required.map_or_else(Vec::new, |ids| require::require_rows(&doc, &ids));
            let mut stderr: String = report.faults.iter().map(|f| format!("FAIL: {f}\n")).collect();
            stderr.extend(missing.iter().map(|f| format!("FAIL: {f}\n")));
            Ok(CommandOutput {
                code: i32::from(!(report.faults.is_empty() && missing.is_empty())),
                stdout,
                stderr,
            })
        }
    }
}

fn run_statement_parity(args: &[String], cwd: &Path) -> Result<CommandOutput, CommandRefusal> {
    let (prefix, positional) = take_flag(args, "--prefix")?;
    let prefix = prefix.ok_or_else(|| CommandRefusal::Usage(format!("statement-parity needs --prefix P; {USAGE}")))?;
    let doc = read_json(&parity_path(&positional, cwd))?;
    let ok = statement_with_prefix_in_four_languages(&doc, &prefix);
    Ok(CommandOutput {
        code: i32::from(!ok),
        stdout: String::new(),
        stderr: if ok {
            String::new()
        } else {
            format!("no statement with prefix {prefix} names a file in all four languages\n")
        },
    })
}

fn run_cone_grounded(args: &[String], cwd: &Path) -> Result<CommandOutput, CommandRefusal> {
    let (suffix, positional) = take_flag(args, "--theorem-suffix")?;
    let suffix =
        suffix.ok_or_else(|| CommandRefusal::Usage(format!("cone-grounded needs --theorem-suffix S; {USAGE}")))?;
    let file = positional
        .first()
        .ok_or_else(|| CommandRefusal::Usage(format!("cone-grounded needs FILE; {USAGE}")))?;
    let path = cwd.join(file);
    let text = std::fs::read_to_string(&path).map_err(|e| CommandRefusal::Io {
        path: path.display().to_string(),
        detail: e.to_string(),
    })?;
    let rows = text
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| {
            serde_json::from_str::<Value>(l).map_err(|e| CommandRefusal::NotJson {
                path: path.display().to_string(),
                detail: e.to_string(),
            })
        })
        .collect::<Result<Vec<_>, _>>()?;
    let ok = cone_has_grounded_theorem(&rows, &suffix);
    Ok(CommandOutput {
        code: i32::from(!ok),
        stdout: String::new(),
        stderr: if ok {
            String::new()
        } else {
            format!("no grounded theorem ends with {suffix}\n")
        },
    })
}

/// `vacuity FILE...`: the [`vacuity::VacuityFault`]s of each Lean file, named by the path as given, one per stderr
/// line; exit 1 when any statement is vacuous, 0 when none is. No file is a usage refusal and an unreadable file an
/// [`CommandRefusal::Io`], so an empty scan never passes.
fn run_vacuity(args: &[String], cwd: &Path) -> Result<CommandOutput, CommandRefusal> {
    if args.is_empty() {
        return Err(CommandRefusal::Usage(format!("vacuity needs FILE...; {USAGE}")));
    }
    let mut faults: Vec<vacuity::VacuityFault> = Vec::new();
    for file in args {
        let path = cwd.join(file);
        let text = std::fs::read_to_string(&path).map_err(|e| CommandRefusal::Io {
            path: path.display().to_string(),
            detail: e.to_string(),
        })?;
        faults.extend(vacuity::vacuity(&text, file));
    }
    Ok(CommandOutput {
        code: i32::from(!faults.is_empty()),
        stdout: format!("vacuity: {} files, {} vacuous statements\n", args.len(), faults.len()),
        stderr: faults.iter().map(|f| format!("{f}\n")).collect(),
    })
}

fn run_json_field_all(args: &[String], cwd: &Path) -> Result<CommandOutput, CommandRefusal> {
    let [file, key, field] = args else {
        return Err(CommandRefusal::Usage(format!("json-field-all FILE KEY FIELD; {USAGE}")));
    };
    let ok = every_element_has_field(&read_json(&cwd.join(file))?, key, field);
    Ok(CommandOutput {
        code: i32::from(!ok),
        stdout: String::new(),
        stderr: if ok {
            String::new()
        } else {
            format!("{file}: {key} is empty or an element lacks {field}\n")
        },
    })
}

fn wall_now() -> String {
    let secs = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_secs());
    let days = (secs / 86_400) as i64;
    let rem = secs % 86_400;
    // civil-from-days (proleptic Gregorian), exact integer arithmetic
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = yoe + era * 400 + i64::from(m <= 2);
    format!(
        "{y:04}-{m:02}-{d:02}T{:02}:{:02}:{:02}Z",
        rem / 3600,
        (rem % 3600) / 60,
        rem % 60
    )
}

/// The repository root the axiom floor scans when `--root` is not given: the working directory, as the oracle does.
const DEFAULT_FLOOR_ROOT: &str = ".";

/// The umst-formal root with symbolic links resolved.
fn canonical_formal_root() -> Result<PathBuf, CommandRefusal> {
    let root = formal_root();
    std::fs::canonicalize(&root).map_err(|e| CommandRefusal::Io {
        path: root.display().to_string(),
        detail: e.to_string(),
    })
}

fn run_lean_axioms(args: &[String], _cwd: &Path) -> Result<CommandOutput, CommandRefusal> {
    let (census_dir, rest) = take_flag(args, "--census-dir")?;
    let (skip_synthetic, _) = take_switch(&rest, "--skip-synthetic");
    let repo = canonical_formal_root()?;
    let ws = workspace_root(&repo, &repo);
    let roots = discover_lean_roots(&ws);
    if roots.is_empty() {
        return Ok(CommandOutput {
            code: 2,
            stdout: String::new(),
            stderr: "check_lean_axioms: no Lean roots discovered\n".to_string(),
        });
    }
    let census = census_of_roots(&ws, &roots);
    let dir = census_dir.map_or_else(
        || {
            let ops = ws.join("workspace").join("ops");
            if ops.is_dir() {
                ops
            } else {
                ws.join("artifacts")
            }
        },
        PathBuf::from,
    );
    let path = dir.join("U1_AXIOM_CENSUS.json");
    let text = census_document(&ws, &census, &wall_now())
        .render(2)
        .map_err(|e| CommandRefusal::Io {
            path: path.display().to_string(),
            detail: e.to_string(),
        })?;
    std::fs::create_dir_all(&dir)
        .and_then(|()| std::fs::write(&path, format!("{text}\n")))
        .map_err(|e| CommandRefusal::Io {
            path: path.display().to_string(),
            detail: e.to_string(),
        })?;
    let count = |t: AxiomTier| census.axioms.iter().filter(|a| a.tier == t).count();
    let mut stdout = format!(
        "check_lean_axioms: census {} axioms={} tier0={} tier1={} tier2={} roots={}\n",
        path.display(),
        census.axioms.len(),
        count(AxiomTier::Physical),
        count(AxiomTier::Crypto),
        count(AxiomTier::Unexpected),
        roots.len()
    );
    if !skip_synthetic {
        match synthetic_tier2_gate() {
            None => stdout.push_str("check_lean_axioms: synthetic Tier-2 detection OK\n"),
            Some(f) => {
                return Ok(CommandOutput {
                    code: 1,
                    stdout,
                    stderr: format!("{f}\n"),
                });
            }
        }
    }
    if census.faults.is_empty() {
        stdout.push_str("check_lean_axioms: OK — Tier-0/1/2 hygiene holds\n");
        return Ok(CommandOutput::ok(stdout));
    }
    let mut stderr = String::from("check_lean_axioms: FAIL\n");
    for f in &census.faults {
        let _ = writeln!(stderr, "  {f}");
    }
    Ok(CommandOutput {
        code: 1,
        stdout,
        stderr,
    })
}

fn run_axiom_floor(args: &[String], cwd: &Path) -> Result<CommandOutput, CommandRefusal> {
    let (root, rest) = take_flag(args, "--root")?;
    let (json_out, rest) = take_flag(&rest, "--json")?;
    let (allow_vendored, _) = take_switch(&rest, "--allow-vendored");
    let root = root.unwrap_or_else(|| DEFAULT_FLOOR_ROOT.to_string());
    let found = floor_scan(&floor_files(&root, cwd));
    if let Some(out) = json_out {
        let text = floor_json(&found).render(1).map_err(|e| CommandRefusal::Io {
            path: out.clone(),
            detail: e.to_string(),
        })?;
        std::fs::write(cwd.join(&out), text).map_err(|e| CommandRefusal::Io {
            path: out.clone(),
            detail: e.to_string(),
        })?;
    }
    let (text, faults) = floor_report(&root, &found, allow_vendored);
    Ok(CommandOutput {
        code: i32::from(!faults.is_empty()),
        stdout: text,
        stderr: String::new(),
    })
}

fn run_witness_grid(args: &[String], cwd: &Path) -> Result<CommandOutput, CommandRefusal> {
    let (write, _) = take_flag(args, "--write")?;
    let doc = witness_grid_document().map_err(|e| CommandRefusal::Constant(e.to_string()))?;
    let payload = format!(
        "{}\n",
        doc.render(2).map_err(|e| CommandRefusal::Io {
            path: "witness grid".to_string(),
            detail: e.to_string()
        })?
    );
    match write {
        None => Ok(CommandOutput::ok(payload)),
        Some(p) => {
            let path = cwd.join(&p);
            let io = |e: std::io::Error| CommandRefusal::Io {
                path: path.display().to_string(),
                detail: e.to_string(),
            };
            if let Some(parent) = path.parent() {
                std::fs::create_dir_all(parent).map_err(io)?;
            }
            std::fs::write(&path, &payload).map_err(io)?;
            let rows = PHYSICAL_MI_FIXTURES_R1.len() + PHYSICAL_MI_FIXTURES_R2.len();
            Ok(CommandOutput::ok(format!("Wrote {} ({rows} rows)\n", path.display())))
        }
    }
}

fn run_anchor_resolve(args: &[String], _cwd: &Path) -> Result<CommandOutput, CommandRefusal> {
    let (dir, _) = take_flag(args, "--workspace")?;
    let repo = canonical_formal_root()?;
    let workspace = dir.map_or_else(|| workspace_root(&repo, &repo).join("workspace"), PathBuf::from);
    let cartridge = workspace.join("umst-concrete-cartridge");
    let src = cartridge.join("crates").join("umst-concrete-cartridge").join("src");
    if !src.is_dir() {
        return Ok(CommandOutput {
            code: 0,
            stdout: String::new(),
            stderr: "SKIP: umst-concrete-cartridge src not present\n".to_string(),
        });
    }
    let mut catalogs = BTreeMap::new();
    for repo_name in ["umst-formal", "umst-formal-double-slit"] {
        let path = workspace.join(repo_name).join("artifacts").join("catalog.json");
        let index = if path.is_file() {
            catalog_index(&read_json(&path)?).map_err(|fault| CommandRefusal::Catalog {
                path: path.display().to_string(),
                detail: fault.to_string(),
            })?
        } else {
            (BTreeSet::new(), BTreeSet::new())
        };
        catalogs.insert(repo_name.to_string(), index);
    }
    let mut anchors = Vec::new();
    for p in walk_files(&src, &|_| false)
        .into_iter()
        .filter(|p| p.extension().and_then(|e| e.to_str()) == Some("rs"))
    {
        if let Some(text) = read_lossy(&p) {
            anchors.extend(mechanised_anchors(&p, &text));
        }
    }
    let calibration = cartridge.join("calibration");
    if calibration.is_dir() {
        for p in walk_files(&calibration, &|name| name == "target")
            .into_iter()
            .filter(|p| matches!(p.extension().and_then(|e| e.to_str()), Some("toml" | "json")))
        {
            if let Some(text) = read_lossy(&p) {
                anchors.extend(profile_anchors(&p, &text));
            }
        }
    }
    let report = resolve_anchors(&anchors, &catalogs);
    let mut stderr: String = report.warnings.iter().map(|w| format!("{w}\n")).collect();
    if !report.faults.is_empty() {
        for f in &report.faults {
            let _ = writeln!(stderr, "FAIL: {f}");
        }
        return Ok(CommandOutput {
            code: 1,
            stdout: String::new(),
            stderr,
        });
    }
    Ok(CommandOutput {
        code: 0,
        stdout: format!(
            "check_formal_anchor_resolve: OK ({} mechanised lean:// anchors)\n",
            report.checked
        ),
        stderr,
    })
}

/// `git -C root ARGS`: its standard output, or the reason it failed.
fn git_out(root: &Path, args: &[&str]) -> Result<String, String> {
    let out = std::process::Command::new("git")
        .arg("-C")
        .arg(root)
        .args(args)
        .output()
        .map_err(|e| e.to_string())?;
    if out.status.success() {
        Ok(String::from_utf8_lossy(&out.stdout).into_owned())
    } else {
        Err(String::from_utf8_lossy(&out.stderr).trim().to_string())
    }
}

const LEAN_WALK_PRUNE: [&str; 6] = [".lake", ".git", "target", "node_modules", "_build", "dist-newstyle"];

/// The Lean declarations of the default targets of the repository at `root`, read by `read`, over the Lean
/// files `files`; the lakefile is `Lean/lakefile.lean`, else `lakefile.lean`.
fn coverage_decls(
    files: &BTreeSet<String>,
    read: &dyn Fn(&str) -> Option<String>,
) -> Result<Vec<coverage::LeanDecl>, CommandRefusal> {
    let refuse = |r: coverage::CoverageRefusal| CommandRefusal::Usage(r.to_string());
    let (lake_dir, lakefile) = ["Lean", ""]
        .iter()
        .find_map(|d| {
            let p = if d.is_empty() { "lakefile.lean".to_string() } else { format!("{d}/lakefile.lean") };
            read(&p).map(|t| ((*d).to_string(), t))
        })
        .ok_or_else(|| CommandRefusal::Io {
            path: "Lean/lakefile.lean".to_string(),
            detail: "no lakefile.lean at Lean/ or the root".to_string(),
        })?;
    let targets = coverage::default_targets(&lakefile).map_err(refuse)?;
    let texts = coverage::default_target_files(&lake_dir, &targets, files, read).map_err(refuse)?;
    coverage::declarations_of(&texts).map_err(refuse)
}

/// The wall time `t` as an RFC 3339 UTC stamp to the second (civil date from days since the epoch).
fn rfc3339(t: std::time::SystemTime) -> Result<String, CommandRefusal> {
    let secs = t
        .duration_since(std::time::UNIX_EPOCH)
        .map_err(|e| CommandRefusal::Io {
            path: "the system clock".to_string(),
            detail: e.to_string(),
        })?
        .as_secs();
    let (days, rem) = (secs / 86_400, secs % 86_400);
    let z = i64::try_from(days).map_err(|e| CommandRefusal::Io {
        path: "the system clock".to_string(),
        detail: e.to_string(),
    })? + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + i64::from(month <= 2);
    Ok(format!(
        "{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}Z",
        rem / 3600,
        (rem % 3600) / 60,
        rem % 60
    ))
}

/// The first line a program prints for `args`, or the refusal naming it.
fn program_line(program: &str, args: &[&str]) -> Result<String, liquid::LiquidRefusal> {
    let unread = |detail: String| liquid::LiquidRefusal::VersionUnread {
        program: program.to_string(),
        detail,
    };
    let out = std::process::Command::new(program)
        .args(args)
        .output()
        .map_err(|e| unread(e.to_string()))?;
    let text = String::from_utf8_lossy(&out.stdout);
    match text.lines().next().map(str::trim) {
        Some(line) if out.status.success() && !line.is_empty() => Ok(line.to_string()),
        _ => Err(unread(format!("exit {} with no version line", out.status))),
    }
}

/// Isolated temporary directory holding only a `z3` entry pointing at the verified modern `z3`
/// binary. Prepending this directory to `cabal`'s `PATH` lets `liquid-fixpoint` resolve the
/// verified `z3` first without exposing sibling binaries in `z3`'s parent directory (e.g.
/// a package-manager `cabal` shadowing an earlier `cabal` on `PATH`). Removed automatically on drop.
struct Z3ShimDir {
    dir: PathBuf,
}

impl Z3ShimDir {
    fn new(z3_path: &Path) -> Result<Self, std::io::Error> {
        static COUNTER: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let seq = COUNTER.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "formal-parity-z3-shim-{}-{seq}",
            std::process::id()
        ));
        std::fs::create_dir_all(&dir)?;
        let link = dir.join("z3");
        match std::fs::remove_file(&link) {
            Ok(()) => {}
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => return Err(e),
        }
        #[cfg(unix)]
        std::os::unix::fs::symlink(z3_path, &link)?;
        #[cfg(not(unix))]
        std::fs::copy(z3_path, &link)?;
        Ok(Self { dir })
    }

    fn path(&self) -> &Path {
        &self.dir
    }
}

impl Drop for Z3ShimDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

/// Remove all LiquidHaskell `.liquid` sidecar cache directories and `liquid-twins` / `dist-newstyle/build`
/// build artifacts under `hdir` so the next `cabal build` is a clean fresh check (preserving any offline
/// `dist-newstyle/src` clones).
fn purge_fresh_liquid_state(
    hdir: &Path,
    builddir: &Path,
    package: &str,
) -> Result<(), CommandRefusal> {
    let io = |path: &Path, detail: String| CommandRefusal::Io {
        path: path.display().to_string(),
        detail,
    };
    let plan_path = builddir.join("cache").join("plan.json");
    match std::fs::read_to_string(&plan_path) {
        Ok(text) => {
            let previous: Value = serde_json::from_str(&text).map_err(|e| CommandRefusal::NotJson {
                path: plan_path.display().to_string(),
                detail: e.to_string(),
            })?;
            if let Some(dir) = liquid::liquid_component_dist_dir(&previous, package) {
                match std::fs::remove_dir_all(&dir) {
                    Ok(()) => {}
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                    Err(e) => return Err(io(&dir, format!("the component build directory cannot be removed: {e}"))),
                }
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => return Err(io(&plan_path, e.to_string())),
    }
    let build_sub = builddir.join("build");
    match std::fs::remove_dir_all(&build_sub) {
        Ok(()) => {}
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => return Err(io(&build_sub, format!("cannot remove dist-newstyle/build: {e}"))),
    }
    liquid::purge_liquid_sidecar_dirs(hdir)
        .map_err(|e| io(hdir, format!("cannot purge .liquid sidecar cache directories: {e}")))?;
    Ok(())
}

/// `liquid-check [--root DIR] [--write]`: build the cabal library liquid-twins of `DIR/Haskell` under the
/// LiquidHaskell plugin, offline in the project's build directory with the component rebuilt, require a SAFE verdict for each of its modules, and either write
/// the liquid ledger (`--write`) or print each module's verdict beside a note of the ledger files that differ (`--require-ledger` refuses them).
fn run_liquid_check(args: &[String], cwd: &Path) -> Result<CommandOutput, CommandRefusal> {
    let (root, args) = take_flag(args, "--root")?;
    let (write, rest) = take_switch(&args, "--write");
    let (require_ledger, rest) = take_switch(&rest, "--require-ledger");
    if let Some(extra) = rest.first() {
        return Err(CommandRefusal::Usage(format!("liquid-check takes no argument {extra}; {USAGE}")));
    }
    let root = root.map_or_else(formal_root, |r| cwd.join(r));
    let haskell = "Haskell";
    let hdir = root.join(haskell);
    let io = |path: &Path, detail: String| CommandRefusal::Io {
        path: path.display().to_string(),
        detail,
    };
    let cabal_files: Vec<PathBuf> = std::fs::read_dir(&hdir)
        .map_err(|e| io(&hdir, e.to_string()))?
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|x| x == "cabal"))
        .collect();
    let [cabal_path] = cabal_files.as_slice() else {
        return Err(io(&hdir, format!("holds {} cabal files, and the liquid step reads exactly one", cabal_files.len())));
    };
    let cabal_text = std::fs::read_to_string(cabal_path).map_err(|e| io(cabal_path, e.to_string()))?;
    let cabal_rel = format!("{haskell}/{}", cabal_path.file_name().map_or_else(String::new, |n| n.to_string_lossy().into_owned()));
    let component = liquid::liquid_component(&cabal_rel, &cabal_text).map_err(CommandRefusal::Liquid)?;
    let project_path = hdir.join("cabal.project");
    let project = std::fs::read_to_string(&project_path).map_err(|e| io(&project_path, e.to_string()))?;
    let compiler = liquid::pinned_compiler(&project).map_err(CommandRefusal::Liquid)?;
    // Each program the check runs is found before the build starts, so an absent or stale one is a typed refusal
    // and never a build that fails or stalls silently.
    let path = std::env::var_os("PATH");
    let cabal_bin = liquid::find_on_path("cabal", path.as_deref(), &|p| p.is_file())
        .map_err(CommandRefusal::Liquid)?;
    liquid::find_on_path(compiler.as_str(), path.as_deref(), &|p| p.is_file())
        .map_err(CommandRefusal::Liquid)?;
    let selected_z3 = liquid::select_z3_on_path(
        path.as_deref(),
        &|p| p.is_file(),
        &|p| program_line(&p.to_string_lossy(), &["--version"]),
    )
    .map_err(CommandRefusal::Liquid)?;
    let z3_shim = Z3ShimDir::new(&selected_z3.path)
        .map_err(|e| io(&selected_z3.path, format!("cannot create isolated z3 shim dir: {e}")))?;
    let cabal_path_env = liquid::prepend_dir_to_path(z3_shim.path(), path.as_deref())
        .map_err(CommandRefusal::Liquid)?;
    let started = std::time::SystemTime::now();
    // The check builds in the project's own build directory (dist-newstyle), which already holds every source the
    // project's packages name (a source-repository-package's clone among them), so the offline build fetches nothing;
    // a build that prints no verdict is refused (LiquidPluginSilent).
    let builddir = hdir.join("dist-newstyle");
    let package = liquid::package_name(&cabal_text).ok_or_else(|| io(cabal_path, "declares no `name:`".to_string()))?;
    let run_once = || -> Result<(std::process::ExitStatus, String), CommandRefusal> {
        purge_fresh_liquid_state(&hdir, &builddir, &package)?;
        let mut cabal_cmd = std::process::Command::new(&cabal_bin);
        cabal_cmd
            .current_dir(&hdir)
            // Offline: the check never fetches a package or a source repository; a source the cabal store and caches do
            // not hold fails the build, typed as LiquidBuildFailed, and its download waits on the operator.
            // -Werror, as the committed Haskell lane builds: the twin modules recompile on every check, so a warning in one
            // fails the check here and never first in the lane.
            .args(["build", "--offline", "-f", liquid::LIQUID_FLAG, "--ghc-options=-Werror"])
            .arg(format!("lib:{}", liquid::LIQUID_COMPONENT))
            .env("PATH", &cabal_path_env);
        let out = cabal_cmd
            .output()
            .map_err(|e| io(&hdir, format!("cabal: {e}")))?;
        let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        Ok((out.status, text))
    };
    let (status_1, text) = run_once()?;
    if !status_1.success() {
        // A read-only check answers the question it was asked: a build LiquidHaskell failed on prints each module's
        // verdict and the failing refinement, and only a build that printed no verdict is a BuildFailed.
        let seen = liquid::module_verdicts(&text).map_err(CommandRefusal::Liquid)?;
        if !write && !seen.is_empty() && !liquid::all_safe(&component, &seen) {
            return Ok(CommandOutput {
                code: 1,
                stdout: liquid::verdict_report(&component, &seen, &text, &[]),
                stderr: String::new(),
            });
        }
        return Err(CommandRefusal::Liquid(liquid::LiquidRefusal::BuildFailed {
            status: status_1.to_string(),
            tail: liquid::failure_tail(&text, 40),
        }));
    }
    let verdicts = liquid::module_verdicts(&text).map_err(CommandRefusal::Liquid)?;
    if verdicts.is_empty() {
        return Err(CommandRefusal::Liquid(liquid::LiquidRefusal::PluginSilent));
    }
    if write {
        // `--write` requires a second independent clean fresh-build run with all `.liquid` sidecar caches and
        // `dist-newstyle/build` purged before it; any disagreement refuses `NonReproducibleLiquidSafe` without
        // touching `liquid_checked.json`.
        let stamp = rfc3339(std::time::SystemTime::now())?;
        let (status_2, text_2) = run_once()?;
        let verdicts_2 = liquid::module_verdicts(&text_2).map_err(CommandRefusal::Liquid)?;
        liquid::require_two_fresh_safe_runs(&component, &verdicts, &verdicts_2, &stamp)
            .map_err(CommandRefusal::Liquid)?;
        if !status_2.success() {
            return Err(CommandRefusal::Liquid(liquid::LiquidRefusal::BuildFailed {
                status: status_2.to_string(),
                tail: liquid::failure_tail(&text_2, 40),
            }));
        }
    }
    let plan = std::fs::read_to_string(builddir.join("cache").join("plan.json"));
    let mut files = BTreeMap::new();
    for module in &component.modules {
        let mut unread = Vec::new();
        for d in &component.source_dirs {
            let rel = liquid::module_path(haskell, d, module);
            match std::fs::read_to_string(root.join(&rel)) {
                Ok(text) => {
                    files.insert(module.clone(), (rel, text));
                    break;
                }
                Err(e) => unread.push(format!("{rel}: {e}")),
            }
        }
        if !files.contains_key(module) {
            return Err(CommandRefusal::Liquid(liquid::LiquidRefusal::ModuleNotSafe {
                module: module.clone(),
                verdict: format!("its source file is unread under every source directory ({})", unread.join("; ")),
            }));
        }
    }
    if !write && !liquid::all_safe(&component, &verdicts) {
        return Ok(CommandOutput {
            code: 1,
            stdout: liquid::verdict_report(&component, &verdicts, &text, &[]),
            stderr: String::new(),
        });
    }
    let entries = liquid::ledger_entries(&component, &verdicts, &files).map_err(CommandRefusal::Liquid)?;
    let plan: Value = plan
        .map_err(|e| io(&builddir, format!("cache/plan.json: {e}")))
        .and_then(|t| {
            serde_json::from_str(&t).map_err(|e| CommandRefusal::NotJson {
                path: "cache/plan.json".to_string(),
                detail: e.to_string(),
            })
        })?;
    let toolchain = liquid::Toolchain {
        ghc: program_line(&compiler, &["--numeric-version"]).map_err(CommandRefusal::Liquid)?,
        liquidhaskell: liquid::plan_version(&plan, "liquidhaskell").map_err(CommandRefusal::Liquid)?,
        liquid_fixpoint: liquid::plan_version(&plan, "liquid-fixpoint").map_err(CommandRefusal::Liquid)?,
        z3: selected_z3.version_line,
    };
    let summary = format!(
        "liquid-check: {} of {} modules of {} SAFE under {} (ghc {}, liquidhaskell {}, liquid-fixpoint {}, {})\n",
        entries.len(),
        component.modules.len(),
        liquid::LIQUID_COMPONENT,
        compiler,
        toolchain.ghc,
        toolchain.liquidhaskell,
        toolchain.liquid_fixpoint,
        toolchain.z3
    );
    let ledger_path = root.join(coverage::LIQUID_LEDGER);
    if write {
        let doc = liquid::ledger_document(&entries, &toolchain, &rfc3339(started)?);
        let body = serde_json::to_string_pretty(&doc).map_err(|e| io(&ledger_path, e.to_string()))?;
        std::fs::write(&ledger_path, format!("{body}\n")).map_err(|e| io(&ledger_path, e.to_string()))?;
        return Ok(CommandOutput::ok(format!("{summary}wrote {}\n", coverage::LIQUID_LEDGER)));
    }
    let read = |rel: &str| std::fs::read_to_string(root.join(rel)).map_err(|e| e.to_string());
    let ledger = coverage::liquid_ledger(&read).map_err(|e| {
        CommandRefusal::Liquid(liquid::LiquidRefusal::LedgerMalformed { detail: e.to_string() })
    })?;
    let stale = liquid::stale_entries(&ledger, &entries);
    let report = liquid::verdict_report(&component, &verdicts, &text, &stale);
    if stale.is_empty() {
        return Ok(CommandOutput::ok(format!("{report}{summary}{} matches the check\n", coverage::LIQUID_LEDGER)));
    }
    // The verdicts stand beside the note; the preflight's step asks for the ledger as well (`--require-ledger`).
    Ok(CommandOutput {
        code: i32::from(require_ledger),
        stdout: format!("{report}{summary}"),
        stderr: if require_ledger {
            format!("{}\n", liquid::LiquidRefusal::LedgerStale { files: stale })
        } else {
            String::new()
        },
    })
}

/// The name of the formal repository at `root`: the last segment of the `path` its committed `umst.toml` declares
/// (`path = "umst/umst-formal"` gives `umst-formal`), the name law tables key their entries by. A checkout, a lane
/// worktree, the preflight's temporary `tree` and close-guard's `git archive` layout all carry the file, whatever their
/// directory is called; a root without the declaration is refused [`CommandRefusal::RepoIdentityUndeclared`].
pub fn repo_identity(root: &Path) -> Result<String, CommandRefusal> {
    let undeclared = || CommandRefusal::RepoIdentityUndeclared { root: root.display().to_string() };
    let text = read_lossy(&root.join("umst.toml")).ok_or_else(undeclared)?;
    text.lines()
        .filter_map(|line| line.split_once('='))
        .find(|(key, _)| key.trim() == "path")
        .map(|(_, value)| value.trim().trim_matches('"'))
        .and_then(|path| path.rsplit('/').next())
        .filter(|name| !name.is_empty())
        .map(str::to_string)
        .ok_or_else(undeclared)
}

/// The name of a typed refusal or fault: the variant its `Debug` form opens with.
fn variant_name<T: fmt::Debug>(value: &T) -> String {
    format!("{value:?}").chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect()
}

/// `coverage` with `--json OUT`: the counts and every refusal as typed fields, so a caller reads the refusals from the
/// file and never from the printed text. A command refusal is written before the refusal is returned.
fn run_coverage(args: &[String], cwd: &Path) -> Result<CommandOutput, CommandRefusal> {
    let (json, args) = take_flag(args, "--json")?;
    let out = json.map(|j| cwd.join(j));
    let result = run_coverage_report(&args, cwd, out.as_deref());
    if let (Err(refusal), Some(path)) = (&result, out.as_deref()) {
        let doc = serde_json::json!({
            "declarations": 0, "admitted": 0, "debt": 0, "paid": 0, "refusals": [],
            "command_refusal": {"kind": variant_name(refusal), "detail": refusal.to_string()},
        });
        let text = serde_json::to_string_pretty(&doc).map_err(|e| CommandRefusal::NotJson {
            path: path.display().to_string(),
            detail: e.to_string(),
        })? + "\n";
        std::fs::write(path, text).map_err(|e| CommandRefusal::Io { path: path.display().to_string(), detail: e.to_string() })?;
    }
    result
}

fn run_coverage_report(args: &[String], cwd: &Path, json_out: Option<&Path>) -> Result<CommandOutput, CommandRefusal> {
    let (root, args) = take_flag(args, "--root")?;
    let (base, args) = take_flag(&args, "--diff")?;
    let (clean, args) = match take_list(&args, "--require-clean") {
        Ok(v) => v,
        Err(_) => return Err(CommandRefusal::Usage(format!("--require-clean needs at least one path; {USAGE}"))),
    };
    let (write_debt, args) = take_switch(&args, "--write-debt");
    let (write_rows, args) = take_switch(&args, "--write-rows");
    let (rebaseline, args) = take_flag(&args, "--rebaseline")?;
    let (ucrs_seq, args) = take_flag(&args, "--ucrs-seq")?;
    let (census, args) = take_flag(&args, "--consumers-from")?;
    let (workspace, args) = take_flag(&args, "--workspace")?;
    let (worklist, args) = take_flag(&args, "--worklist")?;
    let (cell_status, args) = take_repeated(&args, "--cell-status")?;
    let rest = args;
    if let Some(extra) = rest.first() {
        return Err(CommandRefusal::Usage(format!("coverage takes no argument {extra}; {USAGE}")));
    }
    let absent_cells = match absent_cell::pair_flags(worklist.as_deref(), &cell_status) {
        Ok(Some((w, dirs))) => Some(
            absent_cell::read_worklist(&cwd.join(w))
                .and_then(|doc| absent_cell::filed_cells(&doc, &dirs.iter().map(|d| cwd.join(d)).collect::<Vec<_>>()))
                .map_err(CommandRefusal::AbsentCell)?,
        ),
        Ok(None) => None,
        Err(r) => return Err(CommandRefusal::AbsentCell(r)),
    };
    let root = root.map_or_else(formal_root, |r| cwd.join(r));
    let repo = repo_identity(&root)?;
    let refuse = |r: coverage::CoverageRefusal| CommandRefusal::Usage(r.to_string());
    let files: BTreeSet<String> = walk_files(&root, &|n| LEAN_WALK_PRUNE.contains(&n))
        .into_iter()
        .filter(|p| p.extension().is_some_and(|e| e == "lean"))
        .filter_map(|p| p.strip_prefix(&root).ok().map(|r| r.to_string_lossy().replace('\\', "/")))
        .collect();
    let read_opt = |rel: &str| read_lossy(&root.join(rel));
    let decls = coverage_decls(&files, &read_opt)?;
    let doc = read_json(&root.join("formal_parity.json"))?;
    let debt_path = root.join(coverage::DEBT_FILE);
    let debt_doc = if debt_path.exists() { Some(read_json(&debt_path)?) } else { None };
    let existing = match &debt_doc {
        Some(d) => Some(coverage::parse_debt(d).map_err(refuse)?),
        None => None,
    };
    let rebaselines = match &debt_doc {
        Some(d) => coverage::parse_rebaselines(d).map_err(refuse)?,
        None => Vec::new(),
    };
    let research_path = root.join(coverage::RESEARCH_FILE);
    let research = if research_path.exists() {
        coverage::parse_research(&read_json(&research_path)?).map_err(refuse)?
    } else {
        Vec::new()
    };
    let (base_rev, absent_base_faults) = match &base {
        Some(explicit) => (explicit.clone(), Vec::new()),
        None => resolve_default_base_rev(&root),
    };
    let (base_debt, base_rebaselines) = match git_out(&root, &["show", &format!("{base_rev}:{}", coverage::DEBT_FILE)]) {
        Ok(text) => {
            let v = serde_json::from_str::<Value>(&text).map_err(|e| CommandRefusal::NotJson {
                path: format!("{base_rev}:{}", coverage::DEBT_FILE),
                detail: e.to_string(),
            })?;
            (
                Some(coverage::parse_debt(&v).map_err(refuse)?),
                coverage::parse_rebaselines(&v).map_err(refuse)?,
            )
        }
        Err(_) => (None, Vec::new()),
    };
    let diff = match &base {
        None => None,
        Some(b) => {
            let io = |detail: String| CommandRefusal::Io {
                path: root.display().to_string(),
                detail: format!("git diff against {b}: {detail}"),
            };
            let mut changed: BTreeSet<String> = git_out(&root, &["diff", "--name-only", "--relative", b])
                .map_err(io)?
                .lines()
                .map(str::to_string)
                .collect();
            changed.extend(
                git_out(&root, &["ls-files", "--others", "--exclude-standard"])
                    .map_err(io)?
                    .lines()
                    .map(str::to_string),
            );
            let mut base_decls = Vec::new();
            for f in changed.iter().filter(|f| f.ends_with(".lean")) {
                if let Ok(text) = git_out(&root, &["show", &format!("{b}:{f}")]) {
                    base_decls.extend(coverage::lean_declarations(f, &text).map_err(refuse)?);
                }
            }
            Some(coverage::DiffInput { base_decls, changed })
        }
    };
    let reader = |rel: &str| std::fs::read_to_string(root.join(rel)).map_err(|e| e.to_string());
    let mut report = coverage::coverage(&coverage::CoverageInput {
        decls: &decls,
        doc: &doc,
        debt: existing.as_ref(),
        base_debt: base_debt.as_ref(),
        rebaselines: &rebaselines,
        base_rebaselines: &base_rebaselines,
        diff: diff.as_ref(),
        research: &research,
        require_clean: clean.as_deref(),
        absent_cells: absent_cells.as_ref(),
        read: &reader,
    })
    .map_err(refuse)?;
    report.faults.extend(absent_base_faults);
    // The commit the debt list is generated from is read before anything is written, so a tree whose HEAD does not
    // read writes nothing.
    let head = if write_debt {
        let read = git_out(&root, &["rev-parse", "--verify", "HEAD"]).map_err(|detail| CommandRefusal::HeadUnreadable {
            root: root.display().to_string(),
            detail,
        })?;
        Some(read.trim().to_string())
    } else {
        None
    };
    let mut stdout = format!("{}\n", report.summary(&repo));
    let (rows_out, rows_report, absent_ws_fault) = run_rows(&root, &repo, &base_rev, census.as_deref().map(|c| cwd.join(c)), write_rows, workspace.as_deref().map(|w| cwd.join(w)).as_deref())?;
    stdout.push_str(&rows_out);
    if let Some(fault) = absent_ws_fault {
        report.faults.push(fault);
    }
    let _ = writeln!(
        stdout,
        "base debt list: {}",
        base_debt.as_ref().map_or_else(
            || format!("absent at {base_rev} (no DebtGrew check)"),
            |b| format!("{} entries at {base_rev}", b.len())
        )
    );
    if let Some(head) = head.as_deref() {
        let (next, rows) = match (&rebaseline, &existing) {
            (Some(kind), Some(old)) => {
                let kind = coverage::DeclKind::parse(kind)
                    .ok_or_else(|| CommandRefusal::Usage(format!("--rebaseline names an unknown kind {kind}; {USAGE}")))?;
                let seq = ucrs_seq
                    .as_deref()
                    .and_then(|n| n.parse::<u64>().ok())
                    .filter(|n| *n > 0)
                    .ok_or_else(|| CommandRefusal::Usage(format!("--rebaseline needs --ucrs-seq N, the ucrs stamp of the widening; {USAGE}")))?;
                coverage::rebaselined_debt(&report, old, &rebaselines, &decls, kind, seq).ok_or_else(|| {
                    CommandRefusal::Usage(format!("the kind {} was re-baselined already: the widening is admitted once", kind.as_str()))
                })?
            }
            (Some(_), None) => {
                return Err(CommandRefusal::Usage(format!("--rebaseline needs an existing debt list; {USAGE}")))
            }
            (None, _) => (coverage::next_debt(&report, existing.as_ref(), &decls), rebaselines.clone()),
        };
        let text = serde_json::to_string_pretty(&coverage::debt_document(&next, head, &rows)).map_err(|e| {
            CommandRefusal::NotJson {
                path: debt_path.display().to_string(),
                detail: e.to_string(),
            }
        })? + "\n";
        std::fs::write(&debt_path, text).map_err(|e| CommandRefusal::Io {
            path: debt_path.display().to_string(),
            detail: e.to_string(),
        })?;
        let _ = writeln!(stdout, "wrote {} with {} entries", debt_path.display(), next.len());
    }
    let mut stderr: String = report.faults.iter().map(|f| format!("FAIL: {f}\n")).collect();
    stderr.extend(rows_report.faults.iter().map(|f| format!("FAIL: {f}\n")));
    if let Some(path) = json_out {
        let entry = |kind: String, detail: String| serde_json::json!({"kind": kind, "detail": detail});
        let refusals: Vec<Value> = report
            .faults
            .iter()
            .map(|f| entry(variant_name(f), f.to_string()))
            .chain(rows_report.faults.iter().map(|f| entry(variant_name(f), f.to_string())))
            .collect();
        let doc = serde_json::json!({
            "declarations": report.declarations, "admitted": report.admitted,
            "debt": existing.as_ref().map_or(0, BTreeSet::len), "paid": report.debt_paid,
            "refusals": refusals, "command_refusal": Value::Null,
        });
        let text = serde_json::to_string_pretty(&doc).map_err(|e| CommandRefusal::NotJson {
            path: path.display().to_string(),
            detail: e.to_string(),
        })? + "\n";
        std::fs::write(path, text).map_err(|e| CommandRefusal::Io { path: path.display().to_string(), detail: e.to_string() })?;
    }
    let written_initial = write_debt && existing.is_none();
    let failing = report
        .faults
        .iter()
        .any(|f| !(written_initial && matches!(f, CoverageFault::LeanOnlyAdded { .. } | CoverageFault::TwinMissing { .. } | CoverageFault::TwinNotProving { .. })));
    Ok(CommandOutput {
        code: i32::from(failing || !rows_report.faults.is_empty()),
        stdout,
        stderr,
    })
}

const CRATE_WALK_PRUNE: [&str; 8] = [".lake", ".git", "target", "node_modules", "_build", "dist-newstyle", ".venv", "_superseded"];

/// The crates of the workspace named by `explicit` (`coverage --workspace DIR`), else the workspace above `root` by
/// identity ('workspace_identity_root'), by package name: the directory of each `Cargo.toml` under its `umst/` with a
/// `[package]` name, the shortest path first when two declare one name (a worktree copy of a repository lies deeper
/// than or beside it); `None` when no workspace holds `root`.
/// Resolve the default base revision when `--diff` is omitted so committed debt additions at `HEAD` are still
/// caught by `DebtGrew`, `UnwiredDebtGrew`, and `TwinDebtGrew`:
/// 1. `git merge-base refs/remotes/origin/main HEAD` when distinct from `HEAD`,
/// 2. else `git merge-base refs/heads/main HEAD` when distinct from `HEAD`,
/// 3. else `HEAD~1` when a parent commit exists.
///
/// When no ancestor commit exists, checks each non-empty debt file's `generated_from`: if it differs from `HEAD`,
/// uses it when reachable in git, otherwise emits [`CoverageFault::AbsentBaseForDebtCheck`].
fn resolve_default_base_rev(root: &Path) -> (String, Vec<CoverageFault>) {
    let head_sha = match git_out(root, &["rev-parse", "--verify", "HEAD"]) {
        Ok(s) => Some(s.trim().to_string()),
        Err(_) => None,
    };
    if let Some(ref head) = head_sha {
        for target in ["refs/remotes/origin/main", "refs/heads/main"] {
            if let Ok(mb) = git_out(root, &["merge-base", target, "HEAD"]) {
                let sha = mb.trim();
                if !sha.is_empty() && sha != head {
                    return (sha.to_string(), Vec::new());
                }
            }
        }
        if let Ok(parent) = git_out(root, &["rev-parse", "--verify", "HEAD~1"]) {
            let sha = parent.trim();
            if !sha.is_empty() && sha != head {
                return (sha.to_string(), Vec::new());
            }
        }
    }
    let mut faults = Vec::new();
    let mut reachable_base: Option<String> = None;
    if let Some(ref head) = head_sha {
        for rel in [coverage::DEBT_FILE, consumer::UNWIRED_FILE, consumer::TWIN_DEBT_FILE] {
            let path = root.join(rel);
            let text = match std::fs::read_to_string(&path) {
                Ok(t) => t,
                Err(_) => continue,
            };
            let val = match serde_json::from_str::<Value>(&text) {
                Ok(v) => v,
                Err(_) => continue,
            };
            let non_empty = val
                .get("entries")
                .and_then(Value::as_array)
                .is_some_and(|a| !a.is_empty());
            if !non_empty {
                continue;
            }
            if let Some(gf) = val.get("generated_from").and_then(Value::as_str) {
                if !gf.is_empty() && gf != head {
                    if git_out(root, &["rev-parse", "--verify", &format!("{gf}^{{commit}}")]).is_ok() {
                        if reachable_base.is_none() {
                            reachable_base = Some(gf.to_string());
                        }
                    } else {
                        faults.push(CoverageFault::AbsentBaseForDebtCheck {
                            file: rel.to_string(),
                            generated_from: gf.to_string(),
                        });
                    }
                }
            }
        }
    }
    let chosen = match reachable_base {
        Some(b) => b,
        None => "HEAD".to_string(),
    };
    (chosen, faults)
}

fn workspace_crates(root: &Path, explicit: Option<&Path>) -> Result<Option<BTreeMap<String, PathBuf>>, CommandRefusal> {
    let found = explicit.map(Path::to_path_buf).or_else(|| workspace_identity_root(root));
    let Some(ws) = found.as_deref() else {
        return Ok(None);
    };
    if !ws.join("umst").is_dir() {
        return Err(CommandRefusal::Usage(format!("the workspace {} holds no umst directory; {USAGE}", ws.display())));
    }
    let name = Regex::new(r#"(?ms)^\[package\][^\[]*?^name\s*=\s*"([^"]+)""#)
        .map_err(|e| CommandRefusal::Usage(format!("the package pattern does not compile: {e}")))?;
    let mut manifests: Vec<PathBuf> = Vec::new();
    let umst_root = ws.join("umst");
    let mut visited_dirs: BTreeSet<(u64, u64)> = BTreeSet::new();
    #[cfg(unix)]
    if let Ok(meta) = std::fs::metadata(&umst_root) {
        use std::os::unix::fs::MetadataExt as _;
        visited_dirs.insert((meta.dev(), meta.ino()));
    }
    let mut stack = vec![umst_root];
    while let Some(dir) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else { continue };
        for e in entries.flatten() {
            let fname = e.file_name().to_string_lossy().into_owned();
            let path = e.path();
            let meta = match std::fs::metadata(&path) {
                Ok(m) => m,
                Err(_) => continue,
            };
            if meta.is_dir() && !CRATE_WALK_PRUNE.contains(&fname.as_str()) {
                #[cfg(unix)]
                {
                    use std::os::unix::fs::MetadataExt as _;
                    if !visited_dirs.insert((meta.dev(), meta.ino())) {
                        continue;
                    }
                }
                stack.push(path);
            } else if meta.is_file() && fname == "Cargo.toml" {
                manifests.push(path);
            }
        }
    }
    manifests.sort_by_key(|p| (p.components().count(), p.clone()));
    let mut out = BTreeMap::new();
    for m in manifests {
        if let Some(text) = read_lossy(&m) {
            if let (Some(c), Some(dir)) = (name.captures(&text), m.parent()) {
                out.entry(c[1].to_string()).or_insert_with(|| dir.to_path_buf());
            }
        }
    }
    Ok(Some(out))
}

/// The `.rs` sources under a crate's `src/`, by path relative to the crate.
fn crate_sources(dir: &Path) -> consumer::CrateSources {
    walk_files(&dir.join("src"), &|n| CRATE_WALK_PRUNE.contains(&n))
        .into_iter()
        .filter(|p| p.extension().is_some_and(|e| e == "rs"))
        .filter_map(|p| {
            let rel = p.strip_prefix(dir).ok()?.to_string_lossy().replace('\\', "/");
            read_lossy(&p).map(|t| (rel, t))
        })
        .collect()
}

/// The consumed rows of a proved-consumer census for `repo`: row id to (crate, item), the crate read from the
/// manifest of the row's first pin and the item its name.
fn census_consumers(census: &Path, repo: &str) -> Result<BTreeMap<String, (String, String)>, CommandRefusal> {
    let doc = read_json(census)?;
    let source = match repo {
        "umst-formal" => "Formal",
        "umst-formal-double-slit" => "DoubleSlit",
        other => {
            return Err(CommandRefusal::Usage(format!(
                "--consumers-from reads the census of umst-formal or umst-formal-double-slit, not {other}"
            )))
        }
    };
    let ws = workspace_root(census.parent().unwrap_or(census), census);
    let bad = |detail: String| CommandRefusal::Catalog {
        path: census.display().to_string(),
        detail,
    };
    let package = Regex::new(r#"(?m)^name\s*=\s*"([^"]+)""#)
        .map_err(|e| bad(format!("the package pattern does not compile: {e}")))?;
    let mut out = BTreeMap::new();
    for row in doc.get("rows").and_then(Value::as_array).ok_or_else(|| bad("no `rows` array".to_string()))? {
        let consumption = row.get("consumption");
        let class = consumption.and_then(|c| c.get("class")).and_then(Value::as_str);
        let row_source = row.get("row").and_then(|r| r.get("source")).and_then(Value::as_str);
        if class != Some("Consumed") || row_source != Some(source) {
            continue;
        }
        let id = row
            .get("row")
            .and_then(|r| r.get("id"))
            .and_then(Value::as_str)
            .ok_or_else(|| bad(format!("a consumed row has no id: {row}")))?;
        let item = consumption
            .and_then(|c| c.get("pins"))
            .and_then(Value::as_array)
            .and_then(|p| p.first())
            .and_then(|p| p.get("carrier"))
            .and_then(|c| c.get("Item"))
            .ok_or_else(|| bad(format!("consumed row {id} has no item pin")))?;
        let name = item.get("name").and_then(Value::as_str).ok_or_else(|| bad(format!("{id}: pin item has no name")))?;
        let manifest = item
            .get("crate_root")
            .and_then(|c| c.get("Manifest"))
            .and_then(Value::as_str)
            .ok_or_else(|| bad(format!("{id}: pin item has no manifest")))?;
        let cargo = ws.join(manifest).join("Cargo.toml");
        let text = std::fs::read_to_string(&cargo).map_err(|e| CommandRefusal::Io {
            path: cargo.display().to_string(),
            detail: e.to_string(),
        })?;
        let krate = package
            .captures(&text)
            .map(|c| c[1].to_string())
            .ok_or_else(|| bad(format!("{} names no package", cargo.display())))?;
        out.insert(id.to_string(), (krate, name.to_string()));
    }
    Ok(out)
}

fn id_list_at(root: &Path, rev: &str, file: &str, schema: &str) -> Result<Option<BTreeSet<String>>, CommandRefusal> {
    match git_out(root, &["show", &format!("{rev}:{file}")]) {
        Err(_) => Ok(None),
        Ok(text) => {
            let v: Value = serde_json::from_str(&text).map_err(|e| CommandRefusal::NotJson {
                path: format!("{rev}:{file}"),
                detail: e.to_string(),
            })?;
            consumer::parse_id_list(&v, schema)
                .map(Some)
                .map_err(|detail| CommandRefusal::Catalog { path: format!("{rev}:{file}"), detail })
        }
    }
}

fn id_list_file(path: &Path, schema: &str) -> Result<Option<BTreeSet<String>>, CommandRefusal> {
    if !path.exists() {
        return Ok(None);
    }
    consumer::parse_id_list(&read_json(path)?, schema)
        .map(Some)
        .map_err(|detail| CommandRefusal::Catalog { path: path.display().to_string(), detail })
}

fn write_text(path: &Path, text: &str) -> Result<(), CommandRefusal> {
    std::fs::write(path, text).map_err(|e| CommandRefusal::Io {
        path: path.display().to_string(),
        detail: e.to_string(),
    })
}

/// The consumer and twin-kind check of the rows, after the `--write-rows` rewrite when asked: the printed lines and
/// the report.
fn run_rows(
    root: &Path,
    repo: &str,
    base_rev: &str,
    census: Option<PathBuf>,
    write_rows: bool,
    workspace: Option<&Path>,
) -> Result<(String, consumer::RowReport, Option<CoverageFault>), CommandRefusal> {
    let parity = root.join("formal_parity.json");
    let unwired_path = root.join(consumer::UNWIRED_FILE);
    let twin_path = root.join(consumer::TWIN_DEBT_FILE);
    let reader = |rel: &str| std::fs::read_to_string(root.join(rel)).map_err(|e| e.to_string());
    let mut out = String::new();
    let crates = workspace_crates(root, workspace)?;
    let sources_of = |krate: &str| crates.as_ref().and_then(|c| c.get(krate)).map(|d| crate_sources(d));
    let resolve = |doc: &Value| {
        consumer::resolve_consumers(doc, &sources_of).map_err(|detail| CommandRefusal::Catalog {
            path: parity.display().to_string(),
            detail,
        })
    };
    if write_rows {
        let text = std::fs::read_to_string(&parity).map_err(|e| CommandRefusal::Io {
            path: parity.display().to_string(),
            detail: e.to_string(),
        })?;
        let mut doc = consumer::ojson::parse(&text).map_err(|detail| CommandRefusal::NotJson {
            path: parity.display().to_string(),
            detail,
        })?;
        let census_rows = match &census {
            Some(c) => census_consumers(c, repo)?,
            None => BTreeMap::new(),
        };
        let (_, tables) = resolve(&read_json(&parity)?)?;
        let consumers = consumer::consumers_to_write(repo, &tables, &census_rows);
        let (unwired, short) = consumer::write_rows(&mut doc, &consumers, &reader).map_err(|detail| {
            CommandRefusal::Catalog {
                path: parity.display().to_string(),
                detail,
            }
        })?;
        // The id lists record the commit they are generated from; it is read before the first write, so a tree whose
        // HEAD does not read writes nothing.
        let head = git_out(root, &["rev-parse", "--verify", "HEAD"])
            .map(|h| h.trim().to_string())
            .map_err(|detail| CommandRefusal::HeadUnreadable {
                root: root.display().to_string(),
                detail,
            })?;
        write_text(&parity, &doc.render())?;
        let unwired = consumer::shrink(id_list_file(&unwired_path, consumer::UNWIRED_SCHEMA)?.as_ref(), &unwired);
        let short = consumer::shrink(id_list_file(&twin_path, consumer::TWIN_DEBT_SCHEMA)?.as_ref(), &short);
        write_text(
            &unwired_path,
            &consumer::id_list_document(
                consumer::UNWIRED_SCHEMA,
                "The formal_parity.json rows of the base commit that name no consumer. Every other row names its consumer: {crate, item} (with key when the item is a law table) or {absent: {cell}}. The list may only shrink: formal-parity coverage refuses an entry the base list does not hold (UnwiredDebtGrew).",
                &head,
                &unwired,
            )
            .render(),
        )?;
        write_text(
            &twin_path,
            &consumer::id_list_document(
                consumer::TWIN_DEBT_SCHEMA,
                "The formal_parity.json rows whose Coq, Agda or Haskell twin does not carry the Lean statement (an axiom-backed proof, a QuickCheck property, or a definition standing for a proof), by the twin_kind each entry carries. The list may only shrink: formal-parity coverage refuses an entry the base list does not hold (TwinDebtGrew).",
                &head,
                &short,
            )
            .render(),
        )?;
        let _ = writeln!(out, "wrote {}, {} ({} rows) and {} ({} rows)", parity.display(), unwired_path.display(), unwired.len(), twin_path.display(), short.len());
    }
    let doc = read_json(&parity)?;
    let (resolution_faults, tables) = match &crates {
        Some(_) => resolve(&doc)?,
        None => (Vec::new(), Vec::new()),
    };
    let unwired = id_list_file(&unwired_path, consumer::UNWIRED_SCHEMA)?;
    let twin_debt = id_list_file(&twin_path, consumer::TWIN_DEBT_SCHEMA)?;
    let base_unwired = id_list_at(root, base_rev, consumer::UNWIRED_FILE, consumer::UNWIRED_SCHEMA)?;
    let base_twin = id_list_at(root, base_rev, consumer::TWIN_DEBT_FILE, consumer::TWIN_DEBT_SCHEMA)?;
    let report = consumer::row_faults(&consumer::RowInput {
        repo,
        doc: &doc,
        unwired: unwired.as_ref(),
        base_unwired: base_unwired.as_ref(),
        twin_debt: twin_debt.as_ref(),
        base_twin_debt: base_twin.as_ref(),
        tables: &tables,
        read: &reader,
    })
    .map_err(|detail| CommandRefusal::Catalog {
        path: parity.display().to_string(),
        detail,
    })?;
    let mut report = report;
    report.faults.extend(resolution_faults);
    let absent_ws_fault = if crates.is_none() {
        coverage::absent_workspace_consumer_fault(&doc)
    } else {
        None
    };
    let _ = writeln!(
        out,
        "{}; consumers resolved against {}",
        report.summary(repo),
        crates.as_ref().map_or_else(
            || "nothing: Absent, no workspace holds the repository".to_string(),
            |c| format!("{} workspace crates, {} law tables read", c.len(), tables.len())
        )
    );
    Ok((out, report, absent_ws_fault))
}

fn workflow_texts(dir: &Path) -> Result<Vec<String>, CommandRefusal> {
    let wf = dir.join(".github").join("workflows");
    let mut files: Vec<PathBuf> = match std::fs::read_dir(&wf) {
        Ok(entries) => entries
            .flatten()
            .map(|e| e.path())
            .filter(|p| p.extension().and_then(|e| e.to_str()) == Some("yml"))
            .collect(),
        Err(_) => Vec::new(),
    };
    files.sort();
    files
        .iter()
        .map(|p| {
            std::fs::read_to_string(p).map_err(|e| CommandRefusal::Io {
                path: p.display().to_string(),
                detail: e.to_string(),
            })
        })
        .collect()
}

/// Dispatch a command line. `cwd` is the directory relative paths resolve against.
#[must_use]
pub fn run(args: &[String], cwd: &Path) -> CommandOutput {
    let result = match args.first().map(String::as_str) {
        Some("statement-parity") => run_statement_parity(&args[1..], cwd),
        Some("cone-grounded") => run_cone_grounded(&args[1..], cwd),
        Some("json-field-all") => run_json_field_all(&args[1..], cwd),
        Some("lean-axioms") => run_lean_axioms(&args[1..], cwd),
        Some("axiom-floor") => run_axiom_floor(&args[1..], cwd),
        Some("witness-grid") => run_witness_grid(&args[1..], cwd),
        Some("anchor-resolve") => run_anchor_resolve(&args[1..], cwd),
        Some("coverage") => run_coverage(&args[1..], cwd),
        Some("liquid-check") => run_liquid_check(&args[1..], cwd),
        Some("vacuity") => run_vacuity(&args[1..], cwd),
        Some("bind-check") => bind_check::run_bind_check(&args[1..], cwd),
        Some("cargo-steps") => {
            let dir = args.get(1).map_or_else(|| cwd.to_path_buf(), |d| cwd.join(d));
            workflow_texts(&dir).map(|t| {
                CommandOutput::ok(
                    cargo_steps(&t)
                        .into_iter()
                        .map(|(wd, cmd)| format!("{wd}\t{cmd}\n"))
                        .collect(),
                )
            })
        }
        Some("docs-lint-steps") => {
            let dir = args.get(1).map_or_else(|| cwd.to_path_buf(), |d| cwd.join(d));
            workflow_texts(&dir)
                .map(|t| CommandOutput::ok(docs_lint_steps(&t).into_iter().map(|l| format!("{l}\n")).collect()))
        }
        Some(flag) if flag.starts_with("--") && flag != "--summary" && flag != "--require" => {
            Err(CommandRefusal::Usage(format!("unknown flag {flag}; {USAGE}")))
        }
        _ => run_parity(args, cwd),
    };
    match result {
        Ok(output) => output,
        Err(refusal) => CommandOutput::refused(&refusal),
    }
}
