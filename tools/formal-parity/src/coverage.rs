// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! Lean coverage ratchet: every declaration of a formal repository that can state a proposition is admitted only
//! when a parity row names it with a proving twin in Coq, Agda and Haskell, or when the repository's
//! `lean_only_debt.json` lists it; the debt list may only shrink.
//!
//! Composition. Types: a declaration is a [`LeanDecl`] of a [`DeclKind`]; a twin's kind is the sum [`TwinKind`]
//! read from its source (a Coq `Admitted`, an Agda `postulate` or a Haskell QuickCheck property is a twin that does
//! not prove); each way a declaration falls short is a variant of [`CoverageFault`], and an input the check cannot
//! read is a [`CoverageRefusal`], never a skipped file. Category: [`coverage`] is a total function from the
//! declarations, the parity document, the debt lists and the twin sources to a [`CoverageReport`]; the faults of
//! two disjoint declaration sets concatenate (the free monoid). Graph: the declarations are the import closure of
//! the roots and globs of every `@[default_target]` library of the lakefile ([`default_target_files`]), so the
//! scan generalises `check_parity`'s `contract_modules` from its listed files to every built Lean file. Exact
//! arithmetic: counts only. Lambda: every function here is pure; reading files and git sit in the command edge
//! of the crate root.

use crate::lean_scan::comment_free_lines;
use crate::{declared, entry_of, Entry};
use regex::Regex;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;

/// The file name of a repository's Lean-only debt list.
pub const DEBT_FILE: &str = "lean_only_debt.json";

/// The document that lists the research paths of the repository: Lean libraries that state a result of a
/// different regime (an interval integral over the reals, say) beside the four-language contract.
pub const RESEARCH_FILE: &str = "research_libraries.json";

/// The schema tag of the debt list.
pub const DEBT_SCHEMA: &str = "umst_lean_only_debt_v1";

/// The three twin languages of a Lean statement, in the order the check visits them.
pub const TWIN_LANGUAGES: [&str; 3] = ["coq", "agda", "haskell"];

/// The kind of a Lean declaration that can state a proposition.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DeclKind {
    Theorem,
    Lemma,
    Axiom,
    Instance,
    /// A `def` whose type is `Prop`.
    DefProp,
    /// An `abbrev` whose type is `Prop`.
    AbbrevProp,
    /// A `structure`, `class` or `inductive` whose type is `Prop`.
    StructureProp,
    Example,
}

impl DeclKind {
    /// Every kind, in the order the report counts them.
    pub const ALL: [Self; 8] = [
        Self::Theorem,
        Self::Lemma,
        Self::Axiom,
        Self::Instance,
        Self::DefProp,
        Self::AbbrevProp,
        Self::StructureProp,
        Self::Example,
    ];

    /// The name of the kind in the debt list and the report.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Theorem => "theorem",
            Self::Lemma => "lemma",
            Self::Axiom => "axiom",
            Self::Instance => "instance",
            Self::DefProp => "def_prop",
            Self::AbbrevProp => "abbrev_prop",
            Self::StructureProp => "structure_prop",
            Self::Example => "example",
        }
    }

    /// The kind named `s` in a debt list.
    #[must_use]
    pub fn parse(s: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|k| k.as_str() == s)
    }

    /// A definition of a proposition: its twin is a definition, never a proof.
    #[must_use]
    pub const fn is_definition(self) -> bool {
        matches!(self, Self::DefProp | Self::AbbrevProp | Self::StructureProp)
    }
}

/// A Lean declaration that can state a proposition. `name` is the short name (the last component of the
/// declared name), or, for an `example` and an unnamed `instance`, the kind followed by its statement, so the
/// identity changes when the statement does.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LeanDecl {
    pub file: String,
    pub name: String,
    pub kind: DeclKind,
    /// The statement: the text from the declared name to `:=`, `|` or `where`, whitespace collapsed.
    pub statement: String,
}

impl LeanDecl {
    /// The key a debt list stores.
    #[must_use]
    pub fn key(&self) -> DebtKey {
        DebtKey {
            file: self.file.clone(),
            name: self.name.clone(),
            kind: self.kind,
        }
    }
}

/// A debt-list entry: a Lean declaration by file, name and kind, so a statement moved to another kind leaves the
/// list.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DebtKey {
    pub file: String,
    pub name: String,
    pub kind: DeclKind,
}

/// What a twin's source proves.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TwinKind {
    /// A closed proof (Coq `Qed`/`Defined`, an Agda definition, a Haskell term of a propositional equality type).
    Proved,
    /// A proof resting on the named axioms (Coq `Axiom`, `Parameter`, `Admitted`; Agda `postulate`).
    AxiomBacked { axioms: Vec<String> },
    /// A definition (Coq `Definition`, an Agda `record` or `data`, a Haskell function or type).
    Spec,
    /// A QuickCheck property (a Haskell `prop_` or a labelled entry of a checked list).
    Property,
    /// A Haskell term with a LiquidHaskell refinement signature (`{-@ name :: … @-}`) in a file the liquid ledger
    /// ([`LIQUID_LEDGER`]) records as checked SAFE at the digest of its present text.
    LiquidChecked,
    /// A Haskell term with a LiquidHaskell refinement signature that no ledger entry vouches for at the present text:
    /// the file was never checked, or changed after its check.
    LiquidUnchecked,
}

impl fmt::Display for TwinKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Proved => write!(f, "Proved"),
            Self::AxiomBacked { axioms } => write!(f, "AxiomBacked{{{}}}", axioms.join(", ")),
            Self::Spec => write!(f, "Spec"),
            Self::Property => write!(f, "Property"),
            Self::LiquidChecked => write!(f, "LiquidChecked"),
            Self::LiquidUnchecked => write!(f, "LiquidUnchecked"),
        }
    }
}

impl TwinKind {
    /// Whether this twin carries the Lean declaration of `kind`: a proof proves a statement, and a definition is
    /// the twin of a definition of a proposition.
    #[must_use]
    pub fn carries(&self, kind: DeclKind) -> bool {
        match self {
            Self::Proved | Self::LiquidChecked => true,
            Self::Spec => kind.is_definition(),
            Self::AxiomBacked { .. } | Self::Property | Self::LiquidUnchecked => false,
        }
    }
}

/// A way a declaration falls short of the ratchet.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CoverageFault {
    /// A declaration no row names and the debt list does not list.
    LeanOnlyAdded { file: String, name: String, kind: DeclKind },
    /// A debt entry the base debt list does not hold.
    DebtGrew { file: String, name: String, kind: DeclKind },
    /// A changed or named statement whose twin in `language` is absent from the row, undeclared, or not in the diff.
    TwinMissing {
        file: String,
        name: String,
        language: &'static str,
    },
    /// A row names a twin of a kind that does not prove the statement.
    TwinNotProving {
        file: String,
        name: String,
        language: &'static str,
        twin: TwinKind,
    },
    /// A row names a declaration under a research path: the research class is not part of the contract.
    ResearchDeclarationUsed { file: String, name: String, row: String },
    /// A declaration under a `--require-clean` path is not fully twinned with a consumer.
    NotClean { file: String, name: String, detail: String },
    /// A `--require-clean` path holds no declaration of a default target.
    RequireCleanEmpty { path: String },
    /// One or more covered parity rows declare a consumer crate, but `--workspace` was omitted and no ancestor
    /// workspace holds the repository.
    AbsentWorkspaceForConsumerRows {
        count: usize,
        sample_rows: Vec<String>,
    },
    /// A non-empty debt file records a `generated_from` commit different from `HEAD`, but the repository has no
    /// readable ancestor base commit to check debt monotonicity against.
    AbsentBaseForDebtCheck {
        file: String,
        generated_from: String,
    },
}

impl fmt::Display for CoverageFault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::LeanOnlyAdded { file, name, kind } => write!(
                f,
                "LeanOnlyAdded: {file}: {} {name} has no four-language row and is not in {DEBT_FILE}",
                kind.as_str()
            ),
            Self::DebtGrew { file, name, kind } => write!(
                f,
                "DebtGrew: {file}: {} {name} was added to {DEBT_FILE}, which may only shrink",
                kind.as_str()
            ),
            Self::TwinMissing { file, name, language } => {
                write!(
                    f,
                    "TwinMissing: {file}: {name} has no {language} twin in the row and the diff"
                )
            }
            Self::TwinNotProving {
                file,
                name,
                language,
                twin,
            } => write!(f, "TwinNotProving: {file}: {name}: the {language} twin is {twin}"),
            Self::ResearchDeclarationUsed { file, name, row } => write!(
                f,
                "ResearchDeclarationUsed: {file}: {name} is under a research path of {RESEARCH_FILE} and row {row} names it"
            ),
            Self::NotClean { file, name, detail } => write!(f, "NotClean: {file}: {name}: {detail}"),
            Self::RequireCleanEmpty { path } => {
                write!(
                    f,
                    "RequireCleanEmpty: {path} holds no declaration of a default lake target"
                )
            }
            Self::AbsentWorkspaceForConsumerRows { count, sample_rows } => write!(
                f,
                "AbsentWorkspaceForConsumerRows: {count} covered parity row(s) declare a consumer crate (e.g. {}), but --workspace was omitted and no ancestor workspace holds the repository; pass --workspace DIR",
                sample_rows.join(", ")
            ),
            Self::AbsentBaseForDebtCheck { file, generated_from } => write!(
                f,
                "AbsentBaseForDebtCheck: {file} records generated_from {generated_from} (!= HEAD) with no readable ancestor commit; pass --diff BASE"
            ),
        }
    }
}

/// Inspect `doc` when no workspace was resolved (`--workspace` omitted and no ancestor workspace holds the repository).
/// Returns a typed [`CoverageFault::AbsentWorkspaceForConsumerRows`] whenever any parity row declares a `consumer`
/// crate (`{"crate": ..., "item": ...}`), so consumer resolution is never silently skipped.
#[must_use]
pub fn absent_workspace_consumer_fault(doc: &Value) -> Option<CoverageFault> {
    let statements = doc.get("statements").and_then(Value::as_array)?;
    let mut count = 0usize;
    let mut sample_rows = Vec::new();
    for row in statements {
        let has_crate_consumer = row
            .get("consumer")
            .and_then(Value::as_object)
            .and_then(|c| c.get("crate"))
            .is_some();
        if has_crate_consumer {
            count += 1;
            if sample_rows.len() < 5 {
                let id = match row.get("id").and_then(Value::as_str) {
                    Some(s) => s.to_string(),
                    None => "<unnamed>".to_string(),
                };
                sample_rows.push(id);
            }
        }
    }
    if count > 0 {
        Some(CoverageFault::AbsentWorkspaceForConsumerRows { count, sample_rows })
    } else {
        None
    }
}

/// An input the coverage check cannot read.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CoverageRefusal {
    /// The lakefile names no `@[default_target]` library.
    NoDefaultTarget,
    /// A root or glob of a default target names no Lean file.
    ModuleAbsent { module: String },
    /// The debt list does not have the shape the check reads.
    DebtMalformed { detail: String },
    /// The liquid ledger is present and is not a liquid ledger.
    LiquidLedgerMalformed { detail: String },
    /// The parity document does not have the shape the check reads.
    ParityMalformed { detail: String },
    /// The research list is present and is not a research list.
    ResearchMalformed { detail: String },
    /// A scanner pattern does not compile.
    Pattern { detail: String },
}

impl fmt::Display for CoverageRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NoDefaultTarget => write!(f, "the lakefile names no @[default_target] lean_lib"),
            Self::ModuleAbsent { module } => {
                write!(f, "the default-target module {module} has no Lean file")
            }
            Self::DebtMalformed { detail } => write!(f, "{DEBT_FILE} is malformed: {detail}"),
            Self::LiquidLedgerMalformed { detail } => write!(f, "LiquidLedgerMalformed: {LIQUID_LEDGER}: {detail}"),
            Self::ParityMalformed { detail } => write!(f, "formal_parity.json is malformed: {detail}"),
            Self::ResearchMalformed { detail } => write!(f, "{RESEARCH_FILE} is malformed: {detail}"),
            Self::Pattern { detail } => write!(f, "a scanner pattern does not compile: {detail}"),
        }
    }
}

fn pattern(p: &str) -> Result<Regex, CoverageRefusal> {
    Regex::new(p).map_err(|e| CoverageRefusal::Pattern { detail: e.to_string() })
}

// ---------------------------------------------------------------------------------------------------------------
// Default lake targets.
// ---------------------------------------------------------------------------------------------------------------

/// A module selector of a library: one module, or a module with all its submodules (Lake's `Foo.*` and `Foo.+`
/// are both read as the module and its submodules, a superset of either, so the scan never misses a built file).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum ModuleGlob {
    One(String),
    Tree(String),
}

/// A `@[default_target]` library of a lakefile: its source directory (relative to the lakefile) and its globs
/// (the roots and the globs together; a library with neither builds the module of its own name).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LibTarget {
    pub name: String,
    pub src_dir: String,
    pub globs: Vec<ModuleGlob>,
}

/// The `@[default_target]` `lean_lib` declarations of a `lakefile.lean`.
///
/// # Errors
///
/// [`CoverageRefusal::NoDefaultTarget`] when there is none.
pub fn default_targets(lakefile: &str) -> Result<Vec<LibTarget>, CoverageRefusal> {
    let lines = comment_free_lines(lakefile);
    let lib_head = pattern(r"^lean_lib\s+(\S+)")?;
    let list = |key: &str| pattern(&format!(r"(?s)\b{key}\s*:=\s*#\[([^\]]*)\]"));
    let (roots_re, globs_re) = (list("roots")?, list("globs")?);
    let src_re = pattern(r#"\bsrcDir\s*:=\s*"([^"]*)""#)?;
    let name_re = pattern(r"`([^\s,`\]]+)")?;
    let mut out = Vec::new();
    let mut pending_default = false;
    let mut i = 0;
    while i < lines.len() {
        let line = lines[i].trim_end();
        if line.trim_start().starts_with("@[") && line.contains("default_target") {
            pending_default = true;
            i += 1;
            continue;
        }
        let Some(cap) = lib_head.captures(line) else {
            if !line.trim().is_empty() && !line.starts_with(char::is_whitespace) {
                pending_default = false;
            }
            i += 1;
            continue;
        };
        let name = cap[1].trim_matches(|c| c == '«' || c == '»').to_string();
        let mut block = String::new();
        i += 1;
        while i < lines.len() && (lines[i].trim().is_empty() || lines[i].starts_with(char::is_whitespace)) {
            block.push_str(&lines[i]);
            block.push('\n');
            i += 1;
        }
        if !std::mem::take(&mut pending_default) {
            continue;
        }
        let mut globs: Vec<ModuleGlob> = [&roots_re, &globs_re]
            .iter()
            .filter_map(|re| re.captures(&block))
            .flat_map(|c| {
                name_re
                    .captures_iter(&c[1])
                    .map(|n| {
                        let m = n[1].trim_matches(|c| c == '«' || c == '»').to_string();
                        match m.strip_suffix(".+").or_else(|| m.strip_suffix(".*")) {
                            Some(stem) => ModuleGlob::Tree(stem.to_string()),
                            None => ModuleGlob::One(m),
                        }
                    })
                    .collect::<Vec<_>>()
            })
            .collect();
        if globs.is_empty() {
            globs.push(ModuleGlob::One(name.clone()));
        }
        globs.sort();
        globs.dedup();
        let src_dir = src_re
            .captures(&block)
            .map_or_else(|| ".".to_string(), |c| c[1].to_string());
        out.push(LibTarget { name, src_dir, globs });
    }
    if out.is_empty() {
        return Err(CoverageRefusal::NoDefaultTarget);
    }
    Ok(out)
}

fn join_rel(dir: &str, rest: &str) -> String {
    let dir = dir.trim_end_matches('/');
    let dir = dir.strip_prefix("./").unwrap_or(dir);
    let rest = rest.strip_prefix("./").unwrap_or(rest);
    if rest.is_empty() || rest == "." {
        return dir.to_string();
    }
    if dir.is_empty() || dir == "." {
        rest.to_string()
    } else {
        format!("{dir}/{rest}")
    }
}

/// The repository-relative path of `module` under the source directory `src` of a lakefile in `lake_dir`.
#[must_use]
pub fn module_path(lake_dir: &str, src: &str, module: &str) -> String {
    join_rel(&join_rel(lake_dir, src), &format!("{}.lean", module.replace('.', "/")))
}

/// The modules a Lean source imports (`import A.B C`, with an optional `public`, `private` or `meta`).
#[must_use]
pub fn imports(text: &str) -> Vec<String> {
    comment_free_lines(text)
        .iter()
        .filter_map(|l| {
            let t = l.trim_start();
            let t = ["public ", "private ", "meta "]
                .iter()
                .fold(t, |acc, p| acc.strip_prefix(p).unwrap_or(acc));
            t.strip_prefix("import ")
                .map(|rest| rest.split_whitespace().map(str::to_string).collect::<Vec<_>>())
        })
        .flatten()
        .collect()
}

/// The repository-relative Lean files of the default targets: the files their globs select and, closed under
/// import, every file of the package that those import. `files` lists every Lean file of the repository (relative
/// paths); `read` gives a file's text. A file outside the package (Mathlib, a sibling repository) is not followed.
///
/// # Errors
///
/// [`CoverageRefusal::ModuleAbsent`] when a root names no file.
pub fn default_target_files(
    lake_dir: &str,
    targets: &[LibTarget],
    files: &BTreeSet<String>,
    read: &dyn Fn(&str) -> Option<String>,
) -> Result<BTreeMap<String, String>, CoverageRefusal> {
    let src_dirs: BTreeSet<&str> = targets.iter().map(|t| t.src_dir.as_str()).collect();
    let mut queue: VecDeque<String> = VecDeque::new();
    for t in targets {
        for g in &t.globs {
            match g {
                ModuleGlob::One(m) => {
                    let p = module_path(lake_dir, &t.src_dir, m);
                    if !files.contains(&p) {
                        return Err(CoverageRefusal::ModuleAbsent { module: m.clone() });
                    }
                    queue.push_back(p);
                }
                ModuleGlob::Tree(m) => {
                    let own = module_path(lake_dir, &t.src_dir, m);
                    let dir = own.trim_end_matches(".lean").to_string() + "/";
                    let selected: Vec<&String> = files.iter().filter(|f| **f == own || f.starts_with(&dir)).collect();
                    if selected.is_empty() {
                        return Err(CoverageRefusal::ModuleAbsent { module: m.clone() });
                    }
                    queue.extend(selected.into_iter().cloned());
                }
            }
        }
    }
    let mut seen: BTreeMap<String, String> = BTreeMap::new();
    while let Some(p) = queue.pop_front() {
        if seen.contains_key(&p) {
            continue;
        }
        let Some(text) = read(&p) else { continue };
        for m in imports(&text) {
            queue.extend(
                src_dirs
                    .iter()
                    .map(|s| module_path(lake_dir, s, &m))
                    .filter(|q| files.contains(q) && !seen.contains_key(q)),
            );
        }
        seen.insert(p, text);
    }
    Ok(seen)
}

// ---------------------------------------------------------------------------------------------------------------
// Declarations.
// ---------------------------------------------------------------------------------------------------------------

const MODIFIERS: &str = r"(?:(?:private|protected|noncomputable|nonrec|unsafe|partial|scoped|local)\s+)*";

/// The public declarations of `text` (the file `file`) that can state a proposition: every non-`private`
/// `theorem`, `lemma`, `instance` and `example`, every `axiom` (including `private axiom`, which is never
/// skipped), and each non-`private` `def`, `abbrev`, `structure`, `class` or `inductive` whose type is `Prop`.
/// `private` non-axiom declarations are internal proof steps, not public contract statements. Comments are
/// removed first, so a commented-out theorem is not a declaration.
///
/// # Errors
///
/// [`CoverageRefusal::Pattern`] when a scanner pattern does not compile.
pub fn lean_declarations(file: &str, text: &str) -> Result<Vec<LeanDecl>, CoverageRefusal> {
    let head = pattern(&format!(
        r"^\s*(?:@\[[^\]]*\]\s*)*({MODIFIERS})(theorem|lemma|axiom|instance|def|abbrev|example|structure|class|inductive)(?:\s+|$)(.*)$"
    ))?;
    let scope_ns = pattern(r"^\s*namespace\s+([^\s]+)\s*$")?;
    let scope_sec = pattern(r"^\s*section(?:\s+([^\s]+))?\s*$")?;
    let scope_end = pattern(r"^\s*end(?:\s+([^\s]+))?\s*$")?;
    let any_head = pattern(&format!(
        r"^\s*(?:@\[[^\]]*\]\s*)*{MODIFIERS}(?:theorem|lemma|axiom|instance|def|abbrev|example|structure|inductive|class|namespace|section|end|open|variable|universe|mutual|attribute|set_option|deriving|#\w+)\b"
    ))?;
    let priority = pattern(r"^\(\s*priority\s*:=[^)]*\)\s*")?;
    let name_re = pattern(r"^([^\s:(){}\[\]⦃⦄]+)")?;
    let prop_type = pattern(r"(?::|→|->)\s*Prop$")?;
    let lines = comment_free_lines(text);
    let mut scopes: Vec<(bool, String)> = Vec::new();
    let mut raw_decls: Vec<(String, String, DeclKind, String)> = Vec::new();
    for (i, line) in lines.iter().enumerate() {
        if let Some(cap) = scope_ns.captures(line) {
            scopes.push((true, cap[1].to_string()));
            continue;
        }
        if let Some(cap) = scope_sec.captures(line) {
            let sec = cap.get(1).map_or_else(String::new, |m| m.as_str().to_string());
            scopes.push((false, sec));
            continue;
        }
        if let Some(cap) = scope_end.captures(line) {
            match cap.get(1).map(|m| m.as_str()) {
                Some(target) => {
                    if let Some(pos) = scopes.iter().rposition(|(_, n)| n == target) {
                        scopes.truncate(pos);
                    } else {
                        scopes.pop();
                    }
                }
                None => {
                    scopes.pop();
                }
            }
            continue;
        }
        let Some(cap) = head.captures(line) else { continue };
        let modifiers = cap.get(1).map_or("", |m| m.as_str());
        let keyword = cap.get(2).map_or("", |m| m.as_str());
        if keyword != "axiom" && modifiers.split_whitespace().any(|tok| tok == "private") {
            continue;
        }
        let mut statement = cap.get(3).map_or("", |m| m.as_str()).to_string();
        for next in lines.iter().skip(i + 1) {
            if statement.contains(":=") || any_head.is_match(next) || next.trim_start().starts_with('|') {
                break;
            }
            statement.push(' ');
            statement.push_str(next);
        }
        let cut = [":=", " where ", "\n|"]
            .iter()
            .filter_map(|m| statement.find(m))
            .min()
            .unwrap_or(statement.len());
        let mut statement = statement[..cut].split_whitespace().collect::<Vec<_>>().join(" ");
        if keyword == "instance" {
            statement = priority.replace(&statement, "").to_string();
        }
        if statement.ends_with(" where") {
            statement.truncate(statement.len() - " where".len());
        }
        let kind = match keyword {
            "theorem" => DeclKind::Theorem,
            "lemma" => DeclKind::Lemma,
            "axiom" => DeclKind::Axiom,
            "instance" => DeclKind::Instance,
            "example" => DeclKind::Example,
            "structure" | "class" | "inductive" if prop_type.is_match(&statement) => DeclKind::StructureProp,
            "def" | "abbrev" if prop_type.is_match(&statement) => {
                if keyword == "def" {
                    DeclKind::DefProp
                } else {
                    DeclKind::AbbrevProp
                }
            }
            _ => continue,
        };
        let named = (kind != DeclKind::Example)
            .then(|| name_re.captures(&statement).map(|c| c[1].to_string()))
            .flatten();
        let (qualified, short) = match named {
            Some(raw) => {
                let ns: Vec<&str> = scopes
                    .iter()
                    .filter(|(is_ns, _)| *is_ns)
                    .map(|(_, n)| n.as_str())
                    .collect();
                let qualified = if ns.is_empty() {
                    raw.clone()
                } else {
                    format!("{}.{raw}", ns.join("."))
                };
                let short = raw.rsplit_once('.').map_or_else(|| raw.clone(), |(_, s)| s.to_string());
                (qualified, short)
            }
            None => {
                let anon = format!("{} {}", kind.as_str(), statement);
                (anon.clone(), anon)
            }
        };
        raw_decls.push((qualified, short, kind, statement));
    }
    let mut short_counts: BTreeMap<String, usize> = BTreeMap::new();
    for (_, short, _, _) in &raw_decls {
        *short_counts.entry(short.clone()).or_insert(0) += 1;
    }
    let out = raw_decls
        .into_iter()
        .map(|(qualified, short, kind, statement)| {
            let collides = matches!(short_counts.get(&short), Some(&n) if n > 1);
            let name = if collides { qualified } else { short };
            LeanDecl {
                file: file.to_string(),
                name,
                kind,
                statement,
            }
        })
        .collect();
    Ok(out)
}

// ---------------------------------------------------------------------------------------------------------------
// Twin kinds.
// ---------------------------------------------------------------------------------------------------------------

fn words_in(text: &str, names: &BTreeSet<String>) -> Vec<String> {
    names
        .iter()
        .filter(|n| {
            Regex::new(&format!(r"(?:^|[^\w'.-]){}(?:[^\w'-]|$)", regex::escape(n))).is_ok_and(|r| r.is_match(text))
        })
        .cloned()
        .collect()
}

fn coq_twin(short: &str, text: &str) -> Result<Option<TwinKind>, CoverageRefusal> {
    let lines = comment_free_coq(text);
    let axiom_re = pattern(r"^\s*(?:Axiom|Parameter|Conjecture|Axioms|Parameters)\s+([\w']+)")?;
    let axioms: BTreeSet<String> = lines
        .iter()
        .filter_map(|l| axiom_re.captures(l).map(|c| c[1].to_string()))
        .collect();
    let decl = pattern(&format!(
        r"^\s*(?:(?:Local|Global|Program|#\[[^\]]*\])\s+)*(Theorem|Lemma|Corollary|Proposition|Fact|Remark|Example|Definition|Fixpoint|CoFixpoint|Record|Structure|Inductive|CoInductive|Class|Instance|Let|Axiom|Parameter|Conjecture)\s+{}(?:[^\w']|$)",
        regex::escape(short)
    ))?;
    let end_re = pattern(r"\b(Qed|Defined|Admitted|Abort|Save)\s*\.")?;
    let Some((at, keyword)) = lines
        .iter()
        .enumerate()
        .find_map(|(i, l)| decl.captures(l).map(|c| (i, c[1].to_string())))
    else {
        return Ok(None);
    };
    let kind = match keyword.as_str() {
        "Axiom" | "Parameter" | "Conjecture" => TwinKind::AxiomBacked {
            axioms: vec![short.to_string()],
        },
        "Theorem" | "Lemma" | "Corollary" | "Proposition" | "Fact" | "Remark" | "Example" => {
            let body: Vec<&String> = lines.iter().skip(at).collect();
            let mut text_body = String::new();
            let mut ending = None;
            for l in body {
                text_body.push_str(l);
                text_body.push('\n');
                if let Some(c) = end_re.captures(l) {
                    ending = Some(c[1].to_string());
                    break;
                }
            }
            match ending.as_deref() {
                Some("Admitted" | "Abort") | None => TwinKind::AxiomBacked {
                    axioms: vec!["Admitted".to_string()],
                },
                Some(_) => {
                    let used = words_in(&text_body, &axioms);
                    if used.is_empty() {
                        TwinKind::Proved
                    } else {
                        TwinKind::AxiomBacked { axioms: used }
                    }
                }
            }
        }
        _ => TwinKind::Spec,
    };
    Ok(Some(kind))
}

/// Coq source lines with `(* … *)` comments removed (comments nest).
fn comment_free_coq(text: &str) -> Vec<String> {
    let mut depth = 0usize;
    text.split('\n')
        .map(|line| {
            let chars: Vec<char> = line.chars().collect();
            let mut kept = String::new();
            let mut i = 0;
            while i < chars.len() {
                let two = (chars[i], chars.get(i + 1).copied());
                if two == ('(', Some('*')) {
                    depth += 1;
                    i += 2;
                } else if two == ('*', Some(')')) && depth > 0 {
                    depth -= 1;
                    i += 2;
                } else {
                    if depth == 0 {
                        kept.push(chars[i]);
                    }
                    i += 1;
                }
            }
            kept
        })
        .collect()
}

/// Agda source lines with `{- … -}` block and `--` line comments removed.
fn comment_free_agda(text: &str) -> Vec<String> {
    let mut depth = 0usize;
    text.split('\n')
        .map(|line| {
            let chars: Vec<char> = line.chars().collect();
            let mut kept = String::new();
            let mut i = 0;
            while i < chars.len() {
                let two = (chars[i], chars.get(i + 1).copied());
                if two == ('{', Some('-')) {
                    depth += 1;
                    i += 2;
                } else if two == ('-', Some('}')) && depth > 0 {
                    depth -= 1;
                    i += 2;
                } else if depth == 0 && two == ('-', Some('-')) {
                    break;
                } else {
                    if depth == 0 {
                        kept.push(chars[i]);
                    }
                    i += 1;
                }
            }
            kept
        })
        .collect()
}

fn indent(l: &str) -> usize {
    l.len() - l.trim_start().len()
}

fn agda_twin(name: &str, text: &str) -> Result<Option<TwinKind>, CoverageRefusal> {
    let lines = comment_free_agda(text);
    let sig = pattern(r"^(\s*)([^\s:]+(?:\s+[^\s:]+)*)\s+:(?:\s|$)")?;
    let mut postulated: BTreeSet<String> = BTreeSet::new();
    let mut in_postulate: Option<usize> = None;
    for l in &lines {
        if l.trim().is_empty() {
            continue;
        }
        if let Some(base) = in_postulate {
            if indent(l) > base {
                if let Some(c) = sig.captures(l) {
                    postulated.extend(c[2].split_whitespace().map(str::to_string));
                }
                continue;
            }
            in_postulate = None;
        }
        if l.trim() == "postulate" || l.trim_start().starts_with("postulate ") {
            in_postulate = Some(indent(l));
        }
    }
    if postulated.contains(name) {
        return Ok(Some(TwinKind::AxiomBacked {
            axioms: vec![name.to_string()],
        }));
    }
    let data = pattern(&format!(r"^\s*(?:record|data)\s+{}(?:\s|$)", regex::escape(name)))?;
    if lines.iter().any(|l| data.is_match(l)) {
        return Ok(Some(TwinKind::Spec));
    }
    let Some((at, base)) = lines.iter().enumerate().find_map(|(i, l)| {
        sig.captures(l)
            .filter(|c| c[2].split_whitespace().any(|n| n == name))
            .map(|c| (i, c[1].len()))
    }) else {
        return Ok(None);
    };
    let mut body = String::new();
    let mut defined = false;
    for l in lines.iter().skip(at + 1) {
        if l.trim().is_empty() {
            continue;
        }
        if indent(l) < base || (indent(l) == base && sig.is_match(l) && !l.trim_start().starts_with(name)) {
            break;
        }
        if indent(l) == base && l.trim_start().starts_with(name) {
            defined = true;
        }
        body.push_str(l);
        body.push('\n');
    }
    if !defined {
        return Ok(None);
    }
    let used = words_in(&body, &postulated);
    Ok(Some(if used.is_empty() {
        TwinKind::Proved
    } else {
        TwinKind::AxiomBacked { axioms: used }
    }))
}

/// The LiquidHaskell annotations that make the checker trust a statement it did not prove: `assume` signatures,
/// `ignore`d and `lazy` (termination-unchecked) bindings, `trusted` modules, and the pragmas that skip a module or
/// switch a check off. A file holding one has its refinement twins counted as axiom-backed by these words.
const LIQUID_TRUST_ESCAPES: &str = r#"\{-@\s*(assume|ignore|lazy|trusted)\b|LIQUID\s+"--(skip-module|no-termination|no-totality|trust-internals|nostructuralterm|no-adt|allow-unsafe-constructors)"#;

fn haskell_twin(name: &str, file: &str, text: &str, ledger: &LiquidLedger) -> Result<Option<TwinKind>, CoverageRefusal> {
    if !declared("haskell", name, text) {
        return Ok(None);
    }
    if name.starts_with('"') || name.starts_with("prop_") {
        return Ok(Some(TwinKind::Property));
    }
    let refined = pattern(&format!(r"(?m)^\{{-@\s*{}\s*::", regex::escape(name)))?;
    if refined.is_match(text) {
        let escapes = pattern(LIQUID_TRUST_ESCAPES)?;
        let used: BTreeSet<String> = escapes
            .captures_iter(text)
            .filter_map(|c| c.get(1).or_else(|| c.get(2)).map(|m| m.as_str().to_string()))
            .collect();
        if !used.is_empty() {
            return Ok(Some(TwinKind::AxiomBacked {
                axioms: used.into_iter().collect(),
            }));
        }
        let vouched = ledger.checked.get(file).is_some_and(|d| *d == text_digest(text));
        return Ok(Some(if vouched {
            TwinKind::LiquidChecked
        } else {
            TwinKind::LiquidUnchecked
        }));
    }
    let sig = pattern(&format!(r"(?m)^{}\s*::((?:.|\n[ \t]+.)*)", regex::escape(name)))?;
    let proves = sig.captures(text).is_some_and(|c| c[1].contains(":~:"));
    Ok(Some(if proves { TwinKind::Proved } else { TwinKind::Spec }))
}

/// The kind of the twin `name` of `language` in its source `text`, or `None` when the source does not declare it.
/// A LiquidHaskell twin read here is [`TwinKind::LiquidUnchecked`], since no ledger is consulted; [`twin_kind_in`]
/// reads one.
///
/// # Errors
///
/// [`CoverageRefusal::Pattern`] when a scanner pattern does not compile.
pub fn twin_kind(language: &str, name: &str, text: &str) -> Result<Option<TwinKind>, CoverageRefusal> {
    twin_kind_in(language, name, "", text, &LiquidLedger::default())
}

/// The kind of the twin `name` of `language` in the source `text` of the repository file `file`, a LiquidHaskell
/// twin read against `ledger`.
///
/// # Errors
///
/// [`CoverageRefusal::Pattern`] when a scanner pattern does not compile.
pub fn twin_kind_in(
    language: &str,
    name: &str,
    file: &str,
    text: &str,
    ledger: &LiquidLedger,
) -> Result<Option<TwinKind>, CoverageRefusal> {
    let short = name.rsplit_once('.').map_or(name, |(_, s)| s);
    match language {
        "coq" => coq_twin(short, text),
        "agda" => agda_twin(short, text),
        "haskell" => haskell_twin(name, file, text, ledger),
        _ => Ok(None),
    }
}

// ---------------------------------------------------------------------------------------------------------------
// The liquid ledger.
// ---------------------------------------------------------------------------------------------------------------

/// The file name of a repository's liquid ledger, written by `formal-parity liquid-check --write`.
pub const LIQUID_LEDGER: &str = "liquid_checked.json";

/// The schema tag of the liquid ledger.
pub const LIQUID_SCHEMA: &str = "umst_liquid_checked_v1";

/// The Haskell files LiquidHaskell checked SAFE: repository path to the SHA-256 (lower-case hex) of the text it
/// checked.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LiquidLedger {
    pub checked: BTreeMap<String, String>,
}

/// The SHA-256 of `text`, in lower-case hex: the digest a ledger entry records and a twin is compared against.
#[must_use]
pub fn text_digest(text: &str) -> String {
    use sha2::Digest as _;
    sha2::Sha256::digest(text.as_bytes())
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

/// The ledger of a liquid-ledger document. An entry whose result is not `SAFE` vouches for nothing and is refused,
/// since the writer records only SAFE files.
///
/// # Errors
///
/// [`CoverageRefusal::LiquidLedgerMalformed`] when the document is not a liquid ledger.
pub fn parse_liquid_ledger(doc: &Value) -> Result<LiquidLedger, CoverageRefusal> {
    let bad = |detail: String| CoverageRefusal::LiquidLedgerMalformed { detail };
    if doc.get("schema").and_then(Value::as_str) != Some(LIQUID_SCHEMA) {
        return Err(bad(format!("schema is not {LIQUID_SCHEMA}")));
    }
    let entries = doc
        .get("entries")
        .and_then(Value::as_array)
        .ok_or_else(|| bad("no `entries` array".to_string()))?;
    let mut checked = BTreeMap::new();
    for e in entries {
        let field = |k: &str| {
            e.get(k)
                .and_then(Value::as_str)
                .map(str::to_string)
                .ok_or_else(|| bad(format!("entry {e} has no string `{k}`")))
        };
        let result = field("result")?;
        if result != "SAFE" {
            return Err(bad(format!("entry {e} records result {result}, and the ledger holds SAFE files only")));
        }
        checked.insert(field("file")?, field("sha256")?);
    }
    Ok(LiquidLedger { checked })
}

/// The liquid ledger of a repository read through `read`: the empty ledger when the repository has no ledger file
/// (every refinement twin then stands unchecked), the parsed ledger otherwise.
///
/// # Errors
///
/// [`CoverageRefusal::LiquidLedgerMalformed`] when the file is present and is not a liquid ledger.
pub fn liquid_ledger(read: &dyn Fn(&str) -> Result<String, String>) -> Result<LiquidLedger, CoverageRefusal> {
    match read(LIQUID_LEDGER) {
        Err(_) => Ok(LiquidLedger::default()),
        Ok(text) => {
            let doc: Value = serde_json::from_str(&text).map_err(|e| CoverageRefusal::LiquidLedgerMalformed {
                detail: format!("{LIQUID_LEDGER} is not JSON: {e}"),
            })?;
            parse_liquid_ledger(&doc)
        }
    }
}

// ---------------------------------------------------------------------------------------------------------------
// The debt list.
// ---------------------------------------------------------------------------------------------------------------

/// One recorded re-baseline of the debt list: the census definition widened to count the declarations of `kind`, and
/// the debt list gained `count` entries of that kind once, at the ucrs stamp `ucrs_seq`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Rebaseline {
    pub kind: DeclKind,
    pub count: usize,
    pub ucrs_seq: u64,
}

/// The re-baseline rows of a debt-list document (none when the document has no `rebaselines` array).
///
/// # Errors
///
/// [`CoverageRefusal::DebtMalformed`] when a row lacks its kind, its count or its ucrs stamp, or two rows name one kind.
pub fn parse_rebaselines(doc: &Value) -> Result<Vec<Rebaseline>, CoverageRefusal> {
    let bad = |detail: String| CoverageRefusal::DebtMalformed { detail };
    let Some(rows) = doc.get("rebaselines") else { return Ok(Vec::new()) };
    let rows = rows.as_array().ok_or_else(|| bad("`rebaselines` is not an array".to_string()))?;
    let mut out: Vec<Rebaseline> = Vec::new();
    for r in rows {
        let kind = r
            .get("kind")
            .and_then(Value::as_str)
            .and_then(DeclKind::parse)
            .ok_or_else(|| bad(format!("re-baseline {r} has no known `kind`")))?;
        let count = r
            .get("count")
            .and_then(Value::as_u64)
            .and_then(|c| usize::try_from(c).ok())
            .ok_or_else(|| bad(format!("re-baseline {r} has no integer `count`")))?;
        let ucrs_seq = r
            .get("ucrs_seq")
            .and_then(Value::as_u64)
            .filter(|n| *n > 0)
            .ok_or_else(|| bad(format!("re-baseline {r} has no `ucrs_seq` stamp")))?;
        if out.iter().any(|o| o.kind == kind) {
            return Err(bad(format!("two re-baselines name the kind {}", kind.as_str())));
        }
        out.push(Rebaseline { kind, count, ucrs_seq });
    }
    Ok(out)
}

/// The entries of a debt-list document.
///
/// # Errors
///
/// [`CoverageRefusal::DebtMalformed`] when the document is not a debt list.
pub fn parse_debt(doc: &Value) -> Result<BTreeSet<DebtKey>, CoverageRefusal> {
    let bad = |detail: String| CoverageRefusal::DebtMalformed { detail };
    if doc.get("schema").and_then(Value::as_str) != Some(DEBT_SCHEMA) {
        return Err(bad(format!("schema is not {DEBT_SCHEMA}")));
    }
    let entries = doc
        .get("entries")
        .and_then(Value::as_array)
        .ok_or_else(|| bad("no `entries` array".to_string()))?;
    entries
        .iter()
        .map(|e| {
            let field = |k: &str| {
                e.get(k)
                    .and_then(Value::as_str)
                    .map(str::to_string)
                    .ok_or_else(|| bad(format!("entry {e} has no string `{k}`")))
            };
            let kind = field("kind")?;
            Ok(DebtKey {
                file: field("file")?,
                name: field("name")?,
                kind: DeclKind::parse(&kind).ok_or_else(|| bad(format!("entry {e} has an unknown kind {kind}")))?,
            })
        })
        .collect()
}

/// The debt-list document of `entries`, generated from the commit `generated_from`.
#[must_use]
pub fn debt_document(entries: &BTreeSet<DebtKey>, generated_from: &str, rebaselines: &[Rebaseline]) -> Value {
    serde_json::json!({
        "schema": DEBT_SCHEMA,
        "rule": "Every Lean declaration of a default lake target that can state a proposition (theorem, lemma, axiom, instance, def or abbrev of a Prop, example) has a formal_parity.json row whose Coq, Agda and Haskell twins prove it, or is listed here. The list was generated once from the Lean sources and may only shrink: `formal-parity coverage` refuses an entry the base list does not hold (DebtGrew), and `formal-parity coverage --write-debt` only removes paid entries.",
        "generated_from": generated_from,
        "rebaselines": rebaselines.iter().map(|r| serde_json::json!({
            "kind": r.kind.as_str(), "count": r.count, "ucrs_seq": r.ucrs_seq
        })).collect::<Vec<_>>(),
        "count": entries.len(),
        "entries": entries.iter().map(|k| serde_json::json!({
            "file": k.file, "name": k.name, "kind": k.kind.as_str()
        })).collect::<Vec<_>>(),
    })
}

// ---------------------------------------------------------------------------------------------------------------
// The coverage check.
// ---------------------------------------------------------------------------------------------------------------

/// How one declaration stands.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Standing {
    /// A row names it and its three twins carry it.
    Admitted { row: String },
    /// No row names it.
    NoRow,
    /// A row names it and these twins fall short.
    TwinsShort { row: String, faults: Vec<CoverageFault> },
}

/// The changed side of a diff: the declarations of the changed Lean files at the base, and every changed path.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct DiffInput {
    pub base_decls: Vec<LeanDecl>,
    pub changed: BTreeSet<String>,
}

/// Everything the coverage check reads.
pub struct CoverageInput<'a> {
    pub decls: &'a [LeanDecl],
    pub doc: &'a Value,
    /// The repository's debt list; `None` when it has none, so every declaration short of a proving row is refused.
    pub debt: Option<&'a BTreeSet<DebtKey>>,
    /// The debt list at the base (`--diff BASE`, else HEAD); `None` when the base has none.
    pub base_debt: Option<&'a BTreeSet<DebtKey>>,
    /// The re-baseline rows of the repository's debt list.
    pub rebaselines: &'a [Rebaseline],
    /// The re-baseline rows of the debt list at the base.
    pub base_rebaselines: &'a [Rebaseline],
    pub diff: Option<&'a DiffInput>,
    /// The research paths ([`RESEARCH_FILE`]); a declaration under one is class Research.
    pub research: &'a [String],
    /// Paths (files or directories) whose every declaration must be fully twinned with a consumer.
    /// `None` when no `--require-clean` path is named.
    pub require_clean: Option<&'a [String]>,
    /// The worklist's filed cells (`--worklist` with `--cell-status`): under `--require-clean`, an absent consumer
    /// naming a filed, open cell is clean ([`crate::absent_cell::judge`]). `None` refuses every absent consumer.
    pub absent_cells: Option<&'a crate::absent_cell::FiledCells>,
    /// The text of a repository-relative file, or the reason it cannot be read.
    pub read: &'a dyn Fn(&str) -> Result<String, String>,
}

/// What the coverage check measured.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct CoverageReport {
    pub declarations: usize,
    /// The declarations of each kind, every kind present (a kind with no declaration counts 0).
    pub by_kind: BTreeMap<DeclKind, usize>,
    pub admitted: usize,
    /// The declarations under a research path (class Research, counted apart from the contract).
    pub research: usize,
    /// Debt declarations with no row.
    pub debt_no_row: usize,
    /// Debt declarations whose row has a twin that does not carry them.
    pub debt_twin_short: usize,
    /// Debt entries that name no current declaration or an admitted one (paid; `--write-debt` removes them).
    pub debt_paid: usize,
    /// The declarations neither admitted nor listed.
    pub unlisted: BTreeSet<DebtKey>,
    /// The declarations a proving four-language row admits.
    pub admitted_keys: BTreeSet<DebtKey>,
    pub faults: Vec<CoverageFault>,
}

impl CoverageReport {
    /// The summary line.
    #[must_use]
    pub fn summary(&self, repo: &str) -> String {
        let kinds: Vec<String> = self
            .by_kind
            .iter()
            .map(|(k, n)| format!("{} {n}", k.as_str()))
            .collect();
        format!(
            "lean coverage: {repo}: {} declarations ({}); admitted by a proving four-language row {}; research class {}; Lean-only debt {} (no row {}, twin not proving {}); paid debt entries {}; refused {}",
            self.declarations,
            kinds.join(", "),
            self.admitted,
            self.research,
            self.debt_no_row + self.debt_twin_short,
            self.debt_no_row,
            self.debt_twin_short,
            self.debt_paid,
            self.faults.len()
        )
    }
}

fn row_index(doc: &Value) -> Result<BTreeMap<(String, String), &Value>, CoverageRefusal> {
    let statements =
        doc.get("statements")
            .and_then(Value::as_array)
            .ok_or_else(|| CoverageRefusal::ParityMalformed {
                detail: "no `statements` array".to_string(),
            })?;
    let mut short_counts: BTreeMap<(String, String), usize> = BTreeMap::new();
    let mut named_rows = Vec::new();
    for st in statements {
        if let Ok(Entry::Named { name, file }) = entry_of(st, "lean") {
            let short = name.rsplit_once('.').map_or(name.clone(), |(_, s)| s.to_string());
            *short_counts.entry((file.clone(), short.clone())).or_insert(0) += 1;
            named_rows.push((file, name, short, st));
        }
    }
    let mut index = BTreeMap::new();
    for (file, name, short, st) in named_rows {
        index.insert((file.clone(), name), st);
        if short_counts.get(&(file.clone(), short.clone())).copied() == Some(1) {
            index.entry((file, short)).or_insert(st);
        }
    }
    Ok(index)
}

/// How `decl` stands against its row (if any).
///
/// # Errors
///
/// [`CoverageRefusal`] when a twin's scanner pattern does not compile.
pub fn standing(
    decl: &LeanDecl,
    row: Option<&Value>,
    read: &dyn Fn(&str) -> Result<String, String>,
    ledger: &LiquidLedger,
) -> Result<Standing, CoverageRefusal> {
    let Some(row) = row else { return Ok(Standing::NoRow) };
    let id = row
        .get("id")
        .and_then(Value::as_str)
        .ok_or_else(|| CoverageRefusal::ParityMalformed {
            detail: format!("a statement naming {}:{} has no string `id`", decl.file, decl.name),
        })?
        .to_string();
    let mut faults = Vec::new();
    for language in TWIN_LANGUAGES {
        let missing = CoverageFault::TwinMissing {
            file: decl.file.clone(),
            name: decl.name.clone(),
            language,
        };
        let Ok(Entry::Named { name, file }) = entry_of(row, language) else {
            faults.push(missing);
            continue;
        };
        let kind = match read(&file) {
            Ok(text) => twin_kind_in(language, &name, &file, &text, ledger)?,
            Err(_) => None,
        };
        match kind {
            None => faults.push(missing),
            Some(k) if k.carries(decl.kind) => {}
            Some(twin) => faults.push(CoverageFault::TwinNotProving {
                file: decl.file.clone(),
                name: decl.name.clone(),
                language,
                twin,
            }),
        }
    }
    Ok(if faults.is_empty() {
        Standing::Admitted { row: id }
    } else {
        Standing::TwinsShort { row: id, faults }
    })
}

fn under(file: &str, path: &str) -> bool {
    let p = path.trim_end_matches('/');
    file == p || file.starts_with(&format!("{p}/"))
}

/// The coverage check of a repository.
///
/// # Errors
///
/// [`CoverageRefusal`] when the parity document is malformed or a scanner pattern does not compile.
pub fn coverage(input: &CoverageInput<'_>) -> Result<CoverageReport, CoverageRefusal> {
    let rows = row_index(input.doc)?;
    let mut report = CoverageReport {
        declarations: input.decls.len(),
        by_kind: DeclKind::ALL.into_iter().map(|k| (k, 0)).collect(),
        ..CoverageReport::default()
    };
    let ledger = liquid_ledger(input.read)?;
    let listed_in = |k: &DebtKey| input.debt.is_some_and(|d| d.contains(k));
    let mut standings: BTreeMap<DebtKey, (Standing, Option<&Value>)> = BTreeMap::new();
    let mut claimed_legacy: BTreeSet<DebtKey> = BTreeSet::new();
    let mut is_listed = |key: &DebtKey| -> bool {
        if let Some(set) = input.debt {
            if set.contains(key) {
                return true;
            }
            if let Some((_, short)) = key.name.rsplit_once('.') {
                let legacy = DebtKey {
                    file: key.file.clone(),
                    name: short.to_string(),
                    kind: key.kind,
                };
                if set.contains(&legacy) && !claimed_legacy.contains(&legacy) {
                    claimed_legacy.insert(legacy);
                    return true;
                }
            }
        }
        false
    };
    for d in input.decls {
        *report.by_kind.entry(d.kind).or_insert(0) += 1;
        let row = rows.get(&(d.file.clone(), d.name.clone())).copied();
        if input.research.iter().any(|p| under(&d.file, p)) {
            report.research += 1;
            if let Some(id) = row.and_then(|r| r.get("id")).and_then(Value::as_str) {
                report.faults.push(CoverageFault::ResearchDeclarationUsed {
                    file: d.file.clone(),
                    name: d.name.clone(),
                    row: id.to_string(),
                });
            }
            continue;
        }
        let s = standing(d, row, input.read, &ledger)?;
        let key = d.key();
        let listed = is_listed(&key);
        match (&s, listed) {
            (Standing::Admitted { .. }, _) => {
                report.admitted += 1;
                report.admitted_keys.insert(key.clone());
            }
            (Standing::NoRow, true) => report.debt_no_row += 1,
            (Standing::TwinsShort { .. }, true) => report.debt_twin_short += 1,
            (Standing::NoRow, false) => {
                report.unlisted.insert(key.clone());
                report.faults.push(CoverageFault::LeanOnlyAdded {
                    file: d.file.clone(),
                    name: d.name.clone(),
                    kind: d.kind,
                });
            }
            (Standing::TwinsShort { faults, .. }, false) => {
                report.unlisted.insert(key.clone());
                report.faults.extend(faults.iter().cloned());
            }
        }
        standings.insert(key, (s, row));
    }
    let current: BTreeSet<DebtKey> = input.decls.iter().map(LeanDecl::key).collect();
    report.debt_paid = input
        .debt
        .into_iter()
        .flatten()
        .filter(|k| !current.contains(k) || report.admitted_keys.contains(k))
        .count();
    if let (Some(base), Some(debt)) = (input.base_debt, input.debt) {
        let grown: Vec<&DebtKey> = debt.difference(base).collect();
        // A kind's growth is admitted only by a re-baseline row this diff adds (the base holds none for the kind)
        // whose count is the number of entries of that kind the list gained.
        let admitted = |kind: DeclKind| {
            let gained = grown.iter().filter(|k| k.kind == kind).count();
            input.rebaselines.iter().any(|r| {
                r.kind == kind && r.count == gained && !input.base_rebaselines.iter().any(|b| b.kind == kind)
            })
        };
        report.faults.extend(grown.iter().filter(|k| !admitted(k.kind)).map(|k| CoverageFault::DebtGrew {
            file: k.file.clone(),
            name: k.name.clone(),
            kind: k.kind,
        }));
    }
    if let Some(diff) = input.diff {
        let base: BTreeMap<DebtKey, &str> = diff
            .base_decls
            .iter()
            .map(|d| (d.key(), d.statement.as_str()))
            .collect();
        for d in input.decls.iter().filter(|d| diff.changed.contains(&d.file)) {
            let key = d.key();
            if base.get(&key) == Some(&d.statement.as_str()) {
                continue;
            }
            let Some((s, row)) = standings.get(&key) else { continue };
            if matches!(s, Standing::NoRow) && !listed_in(&key) {
                continue;
            }
            for language in TWIN_LANGUAGES {
                let in_diff = row
                    .and_then(|r| match entry_of(r, language) {
                        Ok(Entry::Named { file, .. }) => Some(file),
                        _ => None,
                    })
                    .is_some_and(|f| diff.changed.contains(&f));
                if !in_diff {
                    report.faults.push(CoverageFault::TwinMissing {
                        file: d.file.clone(),
                        name: d.name.clone(),
                        language,
                    });
                }
            }
        }
    }
    for path in input.require_clean.into_iter().flatten() {
        let selected: Vec<&LeanDecl> = input.decls.iter().filter(|d| under(&d.file, path)).collect();
        if selected.is_empty() {
            report
                .faults
                .push(CoverageFault::RequireCleanEmpty { path: path.clone() });
        }
        for d in selected {
            let Some((s, row)) = standings.get(&d.key()) else {
                continue;
            };
            let detail = match s {
                Standing::NoRow => Some("no four-language row".to_string()),
                Standing::TwinsShort { faults, .. } => {
                    Some(faults.iter().map(ToString::to_string).collect::<Vec<_>>().join("; "))
                }
                Standing::Admitted { row: id } => row.and_then(|r| {
                    match (r.get("consumer").map(crate::consumer::Consumer::parse), input.absent_cells) {
                        (Some(Ok(crate::consumer::Consumer::Item { .. })), _) => None,
                        (Some(Ok(crate::consumer::Consumer::Absent { cell })), Some(filed)) => {
                            crate::absent_cell::judge(id, &cell, filed).err().map(|f| f.to_string())
                        }
                        _ => Some(format!("row {id} names no consumer item")),
                    }
                }),
            };
            if let Some(detail) = detail {
                report.faults.push(CoverageFault::NotClean {
                    file: d.file.clone(),
                    name: d.name.clone(),
                    detail,
                });
            }
        }
    }
    Ok(report)
}

/// The research paths of the research list.
///
/// # Errors
///
/// [`CoverageRefusal::ResearchMalformed`] when the document has no `paths` array of strings.
pub fn parse_research(doc: &Value) -> Result<Vec<String>, CoverageRefusal> {
    let bad = |detail: String| CoverageRefusal::ResearchMalformed { detail };
    let paths = doc
        .get("paths")
        .and_then(Value::as_array)
        .ok_or_else(|| bad("no `paths` array".to_string()))?;
    paths
        .iter()
        .map(|p| {
            p.as_str()
                .map(str::to_string)
                .ok_or_else(|| bad(format!("a path is not a string: {p}")))
        })
        .collect()
}

/// The debt list `--write-debt` writes: with no existing list, every declaration not admitted; with one, the
/// existing entries that are still declared and not admitted (the list only shrinks).
#[must_use]
pub fn next_debt(
    report: &CoverageReport,
    existing: Option<&BTreeSet<DebtKey>>,
    decls: &[LeanDecl],
) -> BTreeSet<DebtKey> {
    let current: BTreeSet<DebtKey> = decls.iter().map(LeanDecl::key).collect();
    match existing {
        None => report.unlisted.clone(),
        Some(old) => old
            .iter()
            .filter(|k| current.contains(k) && !report.admitted_keys.contains(k))
            .cloned()
            .collect(),
    }
}

/// The declarations of the default-target Lean files.
///
/// # Errors
///
/// [`CoverageRefusal::Pattern`] when a scanner pattern does not compile.
pub fn declarations_of(files: &BTreeMap<String, String>) -> Result<Vec<LeanDecl>, CoverageRefusal> {
    let mut out = Vec::new();
    for (file, text) in files {
        out.extend(lean_declarations(file, text)?);
    }
    Ok(out)
}

/// The debt list `--write-debt --rebaseline KIND` writes when the census definition widens to count `kind`: the
/// still-declared, unadmitted existing entries plus every unlisted declaration of `kind`, with the re-baseline row
/// that records how many entries of that kind it added, stamped `ucrs_seq`. A kind already re-baselined is refused
/// (`None`): the widening is admitted once.
#[must_use]
pub fn rebaselined_debt(
    report: &CoverageReport,
    existing: &BTreeSet<DebtKey>,
    prior: &[Rebaseline],
    decls: &[LeanDecl],
    kind: DeclKind,
    ucrs_seq: u64,
) -> Option<(BTreeSet<DebtKey>, Vec<Rebaseline>)> {
    if prior.iter().any(|r| r.kind == kind) {
        return None;
    }
    let mut next = next_debt(report, Some(existing), decls);
    let before = next.len();
    next.extend(report.unlisted.iter().filter(|k| k.kind == kind).cloned());
    let mut rows = prior.to_vec();
    rows.push(Rebaseline { kind, count: next.len() - before, ucrs_seq });
    Some((next, rows))
}
