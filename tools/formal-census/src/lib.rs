// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! Machine-checked census tools: the frozen Python scripts `formal_census.py`, `theatre_census.py`,
//! `lean_declaration_stats.py`, `formal_gaps.py` and `lean_decl_stats.py` are the differential oracles of
//! `tests/matches_the_frozen_scripts.rs`. Lean comment-aware scans use [`formal_parity::lean_scan`] only.

use chrono::{SecondsFormat, Utc};
use formal_parity::lean_scan;
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::{json, Map, Value};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;
use thiserror::Error;

/// Every refusal names its cause; library code does not panic on bad input.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum CensusFault {
    #[error("git ls-files failed under {root}: {detail}")]
    GitLsFiles { root: String, detail: String },
    #[error("{path} cannot be read: {detail}")]
    Unreadable { path: String, detail: String },
    #[error("{path} cannot be written: {detail}")]
    Unwritable { path: String, detail: String },
    #[error("usage: {detail}")]
    Usage { detail: String },
    #[error("lakefile: {detail}")]
    Lakefile { detail: String },
    #[error("missing {path}")]
    Missing { path: String },
    #[error("snapshot verify: {detail}")]
    Snapshot { detail: String },
    #[error("formal gaps check: {detail}")]
    GapsCheck { detail: String },
    #[error("not a directory: {path}")]
    NotDirectory { path: String },
    #[error("regex: {detail}")]
    Regex { detail: String },
    #[error("json: {detail}")]
    Json { detail: String },
    #[error("command: {detail}")]
    Command { detail: String },
}

pub type CensusResult<T> = Result<T, CensusFault>;

const SUPERSEDED: &str = "Superseded by FORMAL-CENSUS-IN-RUST";

/// The five frozen scripts must carry this header (the only edit at close).
#[must_use]
pub fn superseded_header_line() -> &'static str {
    SUPERSEDED
}

/// The umst-formal repository root (two levels above `tools/formal-census`).
#[must_use]
pub fn formal_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .map_or_else(|| PathBuf::from("."), Path::to_path_buf)
}

/// Monorepo root (parents of umst-formal-double-slit scripts: formal_gaps uses `parents[3]`).
#[must_use]
pub fn workspace_root_from_double_slit(ds_root: &Path) -> PathBuf {
    ds_root
        .parent()
        .and_then(Path::parent)
        .and_then(Path::parent)
        .map_or_else(|| ds_root.to_path_buf(), Path::to_path_buf)
}

fn compile_re(pattern: &str) -> CensusResult<Regex> {
    Regex::new(pattern).map_err(|e| CensusFault::Regex {
        detail: e.to_string(),
    })
}

macro_rules! re {
    ($pat:expr) => {{
        static CELL: OnceLock<Result<Regex, String>> = OnceLock::new();
        match CELL.get_or_init(|| Regex::new($pat).map_err(|e| e.to_string())) {
            Ok(r) => Ok(r),
            Err(e) => Err(CensusFault::Regex {
                detail: e.clone(),
            }),
        }
    }};
}

/// Lean sources with block and line comments removed via `lean_scan`.
#[must_use]
pub fn lean_comment_stripped(text: &str) -> String {
    lean_scan::comment_free_lines(text).join("\n")
}

/// Lean text the frozen `formal_census.py` / `theatre_census.py` scripts measure (`strip_comments`).
fn lean_oracle_text(text: &str) -> String {
    strip_comments(text, "--", ("/-", "-/"))
}

/// Port of `formal_census.strip_comments` for Coq and Agda (Lean uses [`lean_comment_stripped`]).
fn strip_comments(text: &str, line_prefix: &str, block: (&str, &str)) -> String {
    let (open, close) = block;
    let mut out = String::new();
    let mut depth = 0usize;
    let mut rest = text;
    while !rest.is_empty() {
        if depth == 0 && rest.starts_with(open) {
            depth += 1;
            rest = &rest[open.len()..];
        } else if depth > 0 && rest.starts_with(close) {
            depth -= 1;
            rest = &rest[close.len()..];
        } else if depth > 0 {
            let ch = rest.chars().next().unwrap_or('\0');
            if ch == '\n' {
                out.push('\n');
            } else {
                out.push(' ');
            }
            rest = &rest[ch.len_utf8()..];
        } else if !line_prefix.is_empty() && rest.starts_with(line_prefix) {
            if let Some(j) = rest.find('\n') {
                rest = &rest[j..];
            } else {
                break;
            }
        } else {
            let ch = rest.chars().next().unwrap_or('\0');
            out.push(ch);
            rest = &rest[ch.len_utf8()..];
        }
    }
    out
}

fn git_ls_files(root: &Path, patterns: &[&str]) -> CensusResult<Vec<String>> {
    let mut cmd = Command::new("git");
    cmd.arg("-C").arg(root).arg("ls-files");
    for p in patterns {
        cmd.arg(p);
    }
    let out = cmd.output().map_err(|e| CensusFault::GitLsFiles {
        root: root.display().to_string(),
        detail: e.to_string(),
    })?;
    if !out.status.success() {
        return Err(CensusFault::GitLsFiles {
            root: root.display().to_string(),
            detail: String::from_utf8_lossy(&out.stderr).into_owned(),
        });
    }
    let mut files: Vec<String> = String::from_utf8_lossy(&out.stdout)
        .split_whitespace()
        .map(str::to_string)
        .collect();
    files.sort();
    files.dedup();
    Ok(files)
}

fn read_utf8(root: &Path, rel: &str) -> CensusResult<String> {
    read_utf8_result(&root.join(rel)).map(|s| s.replace('\u{fffd}', ""))
}

fn read_utf8_result(path: &Path) -> CensusResult<String> {
    fs::read_to_string(path).map_err(|e| CensusFault::Unreadable {
        path: path.display().to_string(),
        detail: e.to_string(),
    })
}

fn regex_capture_end(cap: &regex::Captures, group: usize) -> CensusResult<usize> {
    cap.get(group)
        .ok_or(CensusFault::Regex {
            detail: format!("regex capture group {group} missing"),
        })
        .map(|m| m.end())
}

fn json_u64_field(v: &Value, path: &str) -> CensusResult<u64> {
    v.as_u64().ok_or(CensusFault::Json {
        detail: format!("missing or non-u64 JSON at {path}"),
    })
}

fn census_count_total(opt: Option<usize>, field: &str) -> CensusResult<usize> {
    opt.ok_or(CensusFault::Json {
        detail: format!("missing {field}"),
    })
}

fn write_utf8(path: &Path, text: &str) -> CensusResult<()> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).map_err(|e| CensusFault::Unwritable {
            path: path.display().to_string(),
            detail: e.to_string(),
        })?;
    }
    fs::write(path, text).map_err(|e| CensusFault::Unwritable {
        path: path.display().to_string(),
        detail: e.to_string(),
    })
}

// --- formal_census -----------------------------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LangCensus {
    pub files: usize,
    pub proved: usize,
    pub definitional: usize,
    pub substantive: usize,
    pub open: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub note: Option<String>,
}

fn lean_ident_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || c == '.'
}

fn substitute_ident(body: &str, var: &str, repl: &str) -> String {
    let mut out = String::new();
    let mut rest = body;
    while !rest.is_empty() {
        if rest.starts_with(var) {
            let before_ok = out.chars().last().map_or(true, |c| !lean_ident_char(c));
            let after_ch = rest[var.len()..].chars().next();
            let after_ok = after_ch.map_or(true, |c| !lean_ident_char(c));
            if before_ok && after_ok {
                out.push_str(repl);
                rest = &rest[var.len()..];
                continue;
            }
        }
        let ch = rest.chars().next().unwrap_or('\0');
        out.push(ch);
        rest = &rest[ch.len_utf8()..];
    }
    out
}

fn lean_lang_census(files: &[String], root: &Path) -> CensusResult<LangCensus> {
    let decl = re!(r"(?m)^(?:private\s+|protected\s+)?(?:@\[[^\]]*\]\s*)?(theorem|lemma)\s+(\S+)(.*)$")?;
    let boundary = re!(
        r"(?m)^(?:@\[|private\s|protected\s|noncomputable\s|theorem\s|lemma\s|def\s|abbrev\s|structure\s|inductive\s|class\s|instance\b|example\b|namespace\s|end\b|section\b|open\s|variable\b|set_option\s|#|attribute\s|macro\b|syntax\b|notation\b|universe\s)"
    )?;
    let closed = re!(
        r"(?m)^\s*(:=\s*)?(by\s+)?(rfl|decide|trivial|native_decide|norm_num|simp|reflexivity|refl|easy)\s*\.?\s*$"
    )?;
    let mut proved = 0usize;
    let mut definitional = 0usize;
    let mut open = 0usize;
    for f in files {
        let text = lean_oracle_text(&read_utf8(root, f)?);
        open += re!(r"\bsorry\b")?.find_iter(&text).count()
            + re!(r"(?m)^\s*axiom\s")?.find_iter(&text).count();
        for m in decl.captures_iter(&text) {
            proved += 1;
            let end = boundary
                .find_at(&text, m.get(0).map_or(0, |g| g.end()))
                .map_or(text.len(), |m| m.start());
            let body = &text[m.get(0).map_or(0, |g| g.start())..end];
            let parts: Vec<&str> = body.splitn(2, ":=").collect();
            let (stmt, proof) = if parts.len() == 2 {
                (parts[0], parts[1].trim())
            } else {
                (body, "")
            };
            let one_step = closed.is_match(&format!(":= {proof}")) && !proof.contains('\n');
            let name = m.get(2).map_or("", |g| g.as_str());
            let kind = m.get(1).map_or("", |g| g.as_str());
            let head_start = kind.len() + 1 + name.len() + 1;
            let head = stmt.get(head_start..).unwrap_or("");
            let binders = re!(r"^\s*[({\[⦃]")?.is_match(head)
                || re!(r"[∀∃→↔]|\bfun\b|Π|Σ")?.is_match(head);
            if one_step && !binders {
                definitional += 1;
            }
        }
    }
    Ok(LangCensus {
        files: files.len(),
        proved,
        definitional,
        substantive: proved.saturating_sub(definitional),
        open,
        note: None,
    })
}

fn coq_lang_census(files: &[String], root: &Path) -> CensusResult<LangCensus> {
    let head = re!(
        r"(?ms)^\s*(Theorem|Lemma|Corollary|Proposition|Fact|Remark|Example)\s+([\w']+)(.*?)Proof\.(.*?)(Qed|Defined|Admitted)\."
    )?;
    let mut proved = 0usize;
    let mut definitional = 0usize;
    let mut open = 0usize;
    let eval = re!(
        r"(?s)^((vm_compute|compute|simpl|cbv|unfold\s[\w' ]+)\s*\.\s*)*(reflexivity|trivial|easy|auto|lia|lra|now\s+\w+)\s*\.?$"
    )?;
    for f in files {
        let text = strip_comments(&read_utf8(root, f)?, "\u{0000}", ("(*", "*)"));
        open += re!(r"\bAdmitted\.|\badmit\s*\.")?.find_iter(&text).count()
            + re!(r"^\s*(Axiom|Parameter|Conjecture)\s")?.find_iter(&text).count();
        for m in head.captures_iter(&text) {
            if m.get(5).map_or("", |g| g.as_str()) == "Admitted" {
                continue;
            }
            proved += 1;
            let stmt = m.get(3).map_or("", |g| g.as_str());
            let proof = m.get(4).map_or("", |g| g.as_str()).trim();
            let binders = re!(r"^\s*\(")?.is_match(stmt)
                || re!(r"\bforall\b|\bexists\b|->|<->")?.is_match(stmt);
            if eval.is_match(proof) && !binders {
                definitional += 1;
            }
        }
    }
    Ok(LangCensus {
        files: files.len(),
        proved,
        definitional,
        substantive: proved.saturating_sub(definitional),
        open,
        note: None,
    })
}

fn agda_lang_census(files: &[String], root: &Path) -> CensusResult<LangCensus> {
    let prop = re!(r"≡|≤|<|≥|>|×|⊎|¬|∀|Σ|∃|→|Dec\b|All\b|Any\b|Admits|Physical|Law")?;
    let mut proved = 0usize;
    let mut definitional = 0usize;
    let mut open = 0usize;
    for f in files {
        let text = strip_comments(&read_utf8(root, f)?, "--", ("{-", "-}"));
        open += re!(r"^\s*postulate\b")?.find_iter(&text).count();
        let lines: Vec<&str> = text.lines().collect();
        for (i, ln) in lines.iter().enumerate() {
            let Some(m) = re!(r"^([^\s:()][^\s:]*)\s+:\s+(.+)$")?.captures(ln) else {
                continue;
            };
            let name = m.get(1).map_or("", |g| g.as_str());
            if matches!(
                name,
                "module" | "open" | "import" | "record" | "data" | "field" | "constructor"
            ) {
                continue;
            }
            let mut typ = m.get(2).map_or("", |g| g.as_str()).to_string();
            let mut j = i + 1;
            while j < lines.len()
                && (lines[j].starts_with(' ') || lines[j].starts_with('\t'))
                && !lines[j].trim().starts_with(name)
            {
                typ.push(' ');
                typ.push_str(lines[j].trim());
                j += 1;
            }
            if !prop.is_match(&typ) || re!(r"\bSet\b\s*$")?.is_match(&typ) {
                continue;
            }
            proved += 1;
            let defn = (j..j.saturating_add(4).min(lines.len()))
                .find_map(|k| lines[k].starts_with(name).then_some(lines[k]))
                .unwrap_or("");
            if re!(r"=\s*refl\s*$")?.is_match(defn)
                && typ.contains('≡')
                && !re!(r"[∀→]|\{|\(")?.is_match(&typ)
            {
                definitional += 1;
            }
        }
    }
    Ok(LangCensus {
        files: files.len(),
        proved,
        definitional,
        substantive: proved.saturating_sub(definitional),
        open,
        note: None,
    })
}

fn haskell_list_props(text: &str) -> CensusResult<usize> {
    let head = re!(r"(?m)^(checks|derivations)\s*::")?;
    let entry = re!(r#"(?m)^\s*[\[,]\s*\(\""#)?;
    let mut props = 0usize;
    for cap in head.captures_iter(text) {
        let name = cap.get(1).map_or("", |g| g.as_str());
        let tail = &text[regex_capture_end(&cap, 0)?..];
        let needle = format!("\n{name} =");
        let Some(off) = tail.find(&needle) else {
            continue;
        };
        let body_start = off + needle.len();
        let body_tail = &tail[body_start..];
        let end = body_tail
            .find("\n ]")
            .or_else(|| body_tail.find("\n\t]"))
            .unwrap_or(body_tail.len());
        props += entry.find_iter(&body_tail[..end]).count();
    }
    Ok(props)
}

fn haskell_lang_census(files: &[String], root: &Path) -> CensusResult<LangCensus> {
    let mut props = 0usize;
    for f in files {
        let text = read_utf8(root, f)?;
        props += re!(r"(?m)^prop_\w+\s*::")?.find_iter(&text).count();
        props += haskell_list_props(&text)?;
    }
    Ok(LangCensus {
        files: files.len(),
        proved: props,
        definitional: 0,
        substantive: props,
        open: 0,
        note: Some(
            "QuickCheck properties and checked statements: tested, not proved".to_string(),
        ),
    })
}

/// Measured census for `root` (umst-formal checkout).
pub fn measure_formal_census(root: &Path) -> CensusResult<BTreeMap<String, LangCensus>> {
    let lean_files: Vec<String> = git_ls_files(root, &["*.lean"])?
        .into_iter()
        .filter(|f| f.starts_with("Lean/") && !f.contains("/.lake/"))
        .collect();
    let mut unchecked = HashSet::new();
    let unchecked_path = root.join("Lean/lean-unchecked.txt");
    if unchecked_path.is_file() {
        let text = read_utf8_result(&unchecked_path)?;
        for ln in text.lines() {
            let t = ln.trim();
            if !t.is_empty() && !t.starts_with('#') {
                let first = t.split_whitespace().next().unwrap_or("");
                unchecked.insert(format!("Lean/{first}"));
            }
        }
    }
    let lean_checked: Vec<String> = lean_files
        .into_iter()
        .filter(|f| !unchecked.contains(f))
        .collect();
    let coq_files: Vec<String> = git_ls_files(root, &["*.v"])?
        .into_iter()
        .filter(|f| f.starts_with("Coq/"))
        .collect();
    let agda_files: Vec<String> = git_ls_files(root, &["*.agda"])?
        .into_iter()
        .filter(|f| f.starts_with("Agda/"))
        .collect();
    let hs_files = git_ls_files(root, &["*.hs"])?;
    let mut out = BTreeMap::new();
    out.insert("Lean".to_string(), lean_lang_census(&lean_checked, root)?);
    out.insert("Coq".to_string(), coq_lang_census(&coq_files, root)?);
    out.insert("Agda".to_string(), agda_lang_census(&agda_files, root)?);
    out.insert(
        "Haskell".to_string(),
        haskell_lang_census(&hs_files, root)?,
    );
    Ok(out)
}

/// README census table markdown.
const CENSUS_LANG_ORDER: [&str; 4] = ["Lean", "Coq", "Agda", "Haskell"];

pub fn formal_census_to_json(c: &BTreeMap<String, LangCensus>) -> CensusResult<Value> {
    let mut obj = Map::new();
    for lang in CENSUS_LANG_ORDER {
        if let Some(v) = c.get(lang) {
            obj.insert(lang.to_string(), serde_json::to_value(v).map_err(|e| CensusFault::Json {
                detail: e.to_string(),
            })?);
        }
    }
    Ok(Value::Object(obj))
}

pub fn formal_census_markdown(c: &BTreeMap<String, LangCensus>) -> String {
    let mut rows = vec![
        "| Language | Files | Proved | Laws (over variables or hypotheses) | Closed computations | Open (sorry, admit, axiom, postulate) |".to_string(),
        "|---|---:|---:|---:|---:|---:|".to_string(),
    ];
    for lang in CENSUS_LANG_ORDER {
        let Some(v) = c.get(lang) else {
            continue;
        };
        let proved = if lang == "Haskell" {
            format!("{} checked", v.proved)
        } else {
            v.proved.to_string()
        };
        rows.push(format!(
            "| {lang} | {} | {proved} | {} | {} | {} |",
            v.files, v.substantive, v.definitional, v.open
        ));
    }
    rows.join("\n")
}

fn replace_census_block(text: &str, table: &str) -> Option<String> {
    let re_block = re!(r"(?s)<!-- census:begin -->\n.*?\n<!-- census:end -->").ok()?;
    if !re_block.is_match(text) {
        return None;
    }
    Some(
        re_block
            .replace(
                text,
                format!("<!-- census:begin -->\n{table}\n<!-- census:end -->"),
            )
            .into_owned(),
    )
}

fn extract_census_block(text: &str) -> Option<String> {
    let cap = re!(r"(?s)<!-- census:begin -->\n(.*?)\n<!-- census:end -->")
        .ok()?
        .captures(text)?;
    cap.get(1).map(|m| m.as_str().trim().to_string())
}

// --- theatre_census ----------------------------------------------------------------------------------------------

type TheatreHit = (String, usize, String);

fn split_statement(decl: &str) -> (String, String, String) {
    let mut depth = 0i32;
    let mut colon: Option<usize> = None;
    let mut byte_i = 0usize;
    while byte_i < decl.len() {
        let rest = &decl[byte_i..];
        let ch = rest.chars().next().unwrap_or('\0');
        if "([{⦃⟨".contains(ch) {
            depth += 1;
        } else if ")]}⦄⟩".contains(ch) {
            depth -= 1;
        } else if depth == 0 && rest.starts_with(":=") {
            if colon.is_none() {
                return (String::new(), decl[..byte_i].to_string(), decl[byte_i + 2..].to_string());
            }
            let c = colon.unwrap_or(byte_i);
            return (
                decl[..c].to_string(),
                decl[c + 1..byte_i].to_string(),
                decl[byte_i + 2..].to_string(),
            );
        } else if depth == 0 && ch == ':' && colon.is_none() {
            colon = Some(byte_i);
        }
        byte_i += ch.len_utf8();
    }
    (decl.to_string(), String::new(), String::new())
}

fn split_top(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut cur = String::new();
    for ch in s.chars() {
        if "([{⟨".contains(ch) {
            depth += 1;
        } else if ")]}⟩".contains(ch) {
            depth -= 1;
        }
        if ch == ',' && depth == 0 {
            out.push(cur);
            cur = String::new();
        } else {
            cur.push(ch);
        }
    }
    out.push(cur);
    out
}

fn ws_norm(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn full_match<'t>(re: &Regex, text: &'t str) -> Option<regex::Captures<'t>> {
    re.captures(text).filter(|cap| cap.get(0).is_some_and(|m| m.as_str() == text))
}

struct DefEntry {
    short_name: String,
    params: String,
    body: String,
}

fn top_level_boundary() -> CensusResult<&'static Regex> {
    re!(r"(?m)^(?:@\[|private\s|protected\s|noncomputable\s|theorem\s|lemma\s|def\s|abbrev\s|structure\s|inductive\s|class\s|instance\b|example\b|namespace\s|end\b|section\b|open\s|variable\b|set_option\s|#|attribute\s|macro\b|syntax\b|notation\b|universe\s)")
}

fn iter_defs(text: &str) -> CensusResult<Vec<DefEntry>> {
    let hdr = re!(
        r"(?m)^(?:private\s+|protected\s+)?(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:def|abbrev)\s+([A-Za-z_][\w.']*)"
    )?;
    let boundary = top_level_boundary()?;
    let mut out = Vec::new();
    for cap in hdr.captures_iter(text) {
        let full = cap.get(1).map_or("", |g| g.as_str());
        let short = full.split('.').next_back().unwrap_or(full).to_string();
        let h_end = regex_capture_end(&cap, 0)?;
        let end = boundary.find_at(text, h_end).map_or(text.len(), |m| m.start());
        let chunk = &text[h_end..end];
        let Some(assign) = chunk.find(":=") else {
            continue;
        };
        out.push(DefEntry {
            short_name: short,
            params: chunk[..assign].to_string(),
            body: chunk[assign + 2..].to_string(),
        });
    }
    Ok(out)
}

fn match_arm_rhs(body: &str) -> Vec<String> {
    let norm = ws_norm(body);
    let mut out = Vec::new();
    for part in norm.split('|') {
        if let Some(idx) = part.find("=>") {
            out.push(part[idx + 2..].trim().to_string());
        }
    }
    out
}

fn literal_defs(text: &str) -> CensusResult<HashMap<String, String>> {
    let literal = re!(
        r#"^\(?\s*(true|false|True|False|"[^"]*"|-?\d[\d_]*(\s*:\s*\w+)?|\.\w+|\w+\.\w+|\[\]|none|\(\))\s*\)?$"#
    )?;
    let connectives = re!(r"\s*(&&|\|\||∧|∨|¬|!|=|≠|\(|\))\s*")?;
    let mut raw = HashMap::new();
    for d in iter_defs(text)? {
        raw.insert(d.short_name, ws_norm(&d.body));
    }
    let mut lit = HashMap::new();
    let mut changed = true;
    while changed {
        changed = false;
        for (name, body) in raw.clone() {
            if lit.contains_key(&name) {
                continue;
            }
            if literal.is_match(&body) {
                lit.insert(name.clone(), body.clone());
                changed = true;
                continue;
            }
            let atoms: Vec<String> = connectives
                .split(&body)
                .filter(|a| !a.is_empty() && !connectives.is_match(a))
                .map(str::to_string)
                .collect();
            if !atoms.is_empty()
                && atoms.iter().all(|a| literal.is_match(a) || lit.contains_key(a))
                && atoms.iter().any(|a| lit.contains_key(a))
            {
                lit.insert(name, body);
                changed = true;
            }
        }
    }
    Ok(lit)
}

fn theatre_in_file(
    text: &str,
    index: &HashMap<String, HashSet<(String, String)>>,
    uses: &HashMap<String, usize>,
) -> CensusResult<Vec<TheatreHit>> {
    let decl = re!(r"(?m)^(?:private\s+|protected\s+)?(?:@\[[^\]]*\]\s*)?(theorem|lemma)\s+(\S+)")?;
    let boundary = top_level_boundary()?;
    let lit = literal_defs(text)?;
    let literal = re!(
        r#"^\(?\s*(true|false|True|False|"[^"]*"|-?\d[\d_]*(\s*:\s*\w+)?|\.\w+|\w+\.\w+|\[\]|none|\(\))\s*\)?$"#
    )?;
    let binder_re = re!(r"[({\[⦃]\s*([^:(){}\[\]⦃⦄]+?)\s*:")?;
    let keywords: HashSet<&str> = [
        "true", "false", "True", "False", "none", "some", "if", "then", "else", "Nat", "String",
        "Bool", "Prop", "Int", "decide", "rfl", "by", "fun", "let", "in",
    ]
    .into_iter()
    .collect();
    let string_ops: HashSet<&str> = [
        "length", "toList", "isEmpty", "size", "data", "utf8ByteSize", "startsWith", "endsWith",
        "isPrefixOf",
    ]
    .into_iter()
    .collect();

    let mut tables = HashSet::new();
    for d in iter_defs(text)? {
        let rhs = match_arm_rhs(&d.body);
        if !rhs.is_empty() && rhs.iter().all(|r| literal.is_match(r)) {
            tables.insert(d.short_name.clone());
        }
    }

    let mut defs: HashMap<String, (Vec<String>, String)> = HashMap::new();
    for d in iter_defs(text)? {
        let params: Vec<String> = re!(r"\(\s*([^:()]+?)\s*:")?
            .find_iter(&d.params)
            .flat_map(|cap| {
                cap
                    .as_str()
                    .trim_matches(|c| c == '(' || c == ')')
                    .split_whitespace()
                    .map(str::to_string)
            })
            .collect();
        defs.insert(d.short_name, (params, ws_norm(&d.body)));
    }

    let mut out = Vec::new();
    let mut seen: HashMap<(String, String), String> = HashMap::new();

    for m in decl.find_iter(text) {
        let end = boundary.find_at(text, m.end()).map_or(text.len(), |x| x.start());
        let (binders, stmt, proof) = split_statement(&text[m.end()..end]);
        let binders_n = ws_norm(&binders);
        let stmt_n = ws_norm(&stmt);
        let proof_n = ws_norm(&proof);
        let line = text[..m.start()].matches('\n').count() + 1;
        let decl_name = text[m.start()..m.end()]
            .split_whitespace()
            .nth(1)
            .unwrap_or("")
            .to_string();
        let short = decl_name.split('.').next_back().unwrap_or(&decl_name).to_string();

        let mut kind: Option<&str> = None;

        if binders_n.is_empty()
            && !re!(r"[∀∃→↔<>≤≥^*/+]|\bfun\b| - ")?.is_match(&stmt_n)
        {
            let idents: Vec<String> = re!(r"[A-Za-z_][\w.']*")?
                .find_iter(&stmt_n)
                .map(|x| x.as_str().to_string())
                .filter(|n| !keywords.contains(n.as_str()))
                .map(|n| n.split('.').next_back().unwrap_or("").to_string())
                .collect();
            if !idents.is_empty() && idents.iter().all(|n| lit.contains_key(n)) {
                kind = Some("literal");
            }
        }

        let use_count = match uses.get(&short) {
            Some(&n) => n,
            None => 0,
        };
        if kind.is_none() && binders_n.is_empty() && use_count <= 1 {
            let idents: Vec<String> = re!(r"[A-Za-z_][\w.']*")?
                .find_iter(&stmt_n)
                .map(|x| x.as_str().to_string())
                .filter(|n| !keywords.contains(n.as_str()))
                .map(|n| n.split('.').next_back().unwrap_or("").to_string())
                .collect();
            if !idents.is_empty()
                && idents.iter().all(|n| lit.contains_key(n))
                && re!(r"[<>≤≥]")?.is_match(&stmt_n)
            {
                kind = Some("unused-literal");
            }
        }

        if kind.is_none() && binders_n.is_empty() && stmt_n.contains('"') {
            let bare = re!(r#""(?:[^"\\]|\\.)*""#)?.replace_all(&stmt_n, "").into_owned();
            let rest: HashSet<String> = re!(r"[A-Za-z_][\w']*")?
                .find_iter(&bare)
                .map(|x| x.as_str().to_string())
                .filter(|n| !keywords.contains(n.as_str()) && !string_ops.contains(n.as_str()))
                .collect();
            if rest.is_empty() {
                kind = Some("literal");
            }
        }

        if kind.is_none() {
            if let Some(sides) = full_match(
                re!(r"\(?(.+?)\)?\s*(=|↔)\s*\(?(.+?)\)?")?,
                &stmt_n,
            ) {
                if sides.get(1).map_or("", |g| g.as_str().trim())
                    == sides.get(3).map_or("", |g| g.as_str().trim())
                {
                    kind = Some("reflexive");
                }
            }
        }

        if kind.is_none() && !proof_n.is_empty() {
            let bound: Vec<String> = binder_re
                .captures_iter(&binders_n)
                .flat_map(|c| {
                    c.get(1)
                        .map_or("", |g| g.as_str())
                        .split_whitespace()
                        .map(str::to_string)
                })
                .collect();
            let proof_stripped = proof_n
                .strip_prefix("by exact ")
                .unwrap_or(&proof_n)
                .to_string();
            let parts: Vec<&str> = proof_stripped.split_whitespace().collect();
            if parts.len() >= 2
                && parts[0] != decl_name.as_str()
                && parts[1..] == bound[..]
                && full_match(re!(r"[A-Za-z_][\w.']*")?, parts[0]).is_some()
            {
                let alias = parts[0].split('.').next_back().unwrap_or(parts[0]);
                if index
                    .get(alias)
                    .is_some_and(|s| s.contains(&(binders_n.clone(), stmt_n.clone())))
                {
                    kind = Some("alias");
                }
            }
        }

        if kind.is_none()
            && stmt_n.contains('∧')
            && full_match(re!(r"⟨.*⟩")?, &proof_n).is_some()
        {
            let bound: HashSet<String> = binder_re
                .captures_iter(&binders_n)
                .flat_map(|c| {
                    c.get(1)
                        .map_or("", |g| g.as_str())
                        .split_whitespace()
                        .map(str::to_string)
                })
                .collect();
            let inner = proof_n.trim_start_matches('⟨').trim_end_matches('⟩');
            let comps = split_top(inner);
            let plain = |c: &str| -> bool {
                let mut c = c.trim().to_string();
                c = re!(r"(\.symm|\.le|\.1|\.2|\.mp|\.mpr)+$")
                    .ok()
                    .map(|r| r.replace(&c, "").into_owned())
                    .unwrap_or(c);
                if c.starts_with('(') && c.ends_with(')') {
                    c = c[1..c.len() - 1].trim().to_string();
                }
                c = re!(r"(\.symm|\.le|\.1|\.2|\.mp|\.mpr)+$")
                    .ok()
                    .map(|r| r.replace(&c, "").into_owned())
                    .unwrap_or(c);
                let toks: Vec<&str> = c.split_whitespace().collect();
                !toks.is_empty()
                    && index.contains_key(toks[0].split('.').next_back().unwrap_or(toks[0]))
                    && toks[1..].iter().all(|t| bound.contains(*t))
            };
            if !comps.is_empty() && comps.iter().all(|c| plain(c)) {
                kind = Some("bundle");
            }
        }

        if kind.is_none() && full_match(re!(r"(by\s+)?(rfl|Iff\.rfl|exact\s+rfl)")?, &proof_n).is_some()
        {
            if let Some(eq) = full_match(re!(r"(.+?)\s+(?:=|↔)\s+(.+)")?, &stmt_n) {
                let left = eq.get(1).map_or("", |g| g.as_str().trim().trim_matches(|c| c == '(' || c == ')'));
                let mut parts: Vec<&str> = left.split_whitespace().collect();
                if !parts.is_empty() {
                    let head = parts.remove(0).split('.').next_back().unwrap_or("");
                    let args: Vec<String> = parts.iter().map(|s| s.to_string()).collect();
                    if let Some((params, body)) = defs.get(head) {
                        if params.len() == args.len() {
                            let mut body = body.clone();
                            for (v, a) in params.iter().zip(args.iter()) {
                                body = substitute_ident(&body, v, a);
                            }
                            if ws_norm(&body) == ws_norm(eq.get(2).map_or("", |g| g.as_str())) {
                                kind = Some("definitional");
                            }
                        }
                    }
                }
            }
        }

        if kind.is_none() && stmt_n == "True" {
            kind = Some("trivial");
        }

        if kind.is_none()
            && full_match(re!(r"(by\s+)?(rfl|decide|exact\s+rfl)")?, &proof_n).is_some()
        {
            if let Some(row) = full_match(
                re!(r"\(?([\w.']+)\s+(\.[\w']+|[A-Z][\w']*\.[\w']+)\)?\s*=\s*(.+)")?,
                &stmt_n,
            ) {
                let f = row.get(1).map_or("", |g| g.as_str()).split('.').next_back().unwrap_or("");
                let v = row.get(3).map_or("", |g| g.as_str()).trim();
                if literal.is_match(v) && tables.contains(f) {
                    kind = Some("table");
                }
            }
        }

        let key = (binders_n.clone(), stmt_n.clone());
        if kind.is_none() && !stmt_n.is_empty() {
            if seen.contains_key(&key) {
                kind = Some("duplicate");
            }
        }
        seen.entry(key).or_insert_with(|| decl_name.clone());

        if let Some(k) = kind {
            out.push((decl_name, line, format!("{k}: {stmt_n}")));
        }
    }
    Ok(out)
}

/// Theatre census keyed by relative Lean path.
pub fn measure_theatre_census(root: &Path) -> CensusResult<BTreeMap<String, Vec<TheatreHit>>> {
    let files = git_ls_files(root, &["Lean/*.lean", "Lean/**/*.lean"])?
        .into_iter()
        .filter(|f| !f.contains("/.lake/"))
        .collect::<Vec<_>>();
    let mut texts = BTreeMap::new();
    for f in &files {
        let raw = read_utf8(root, f)?;
        texts.insert(f.clone(), lean_oracle_text(&raw));
    }
    let alltext = texts.values().cloned().collect::<Vec<_>>().join("\n");
    let mut uses: HashMap<String, usize> = HashMap::new();
    // Match `theatre_census.py` USES tokenization (no `.` in the word tail).
    if let Ok(word) = re!(r"[A-Za-z_][\w']*") {
        for m in word.find_iter(&alltext) {
            *uses.entry(m.as_str().to_string()).or_insert(0) += 1;
        }
    }
    let mut index: HashMap<String, HashSet<(String, String)>> = HashMap::new();
    let decl = re!(r"(?m)^(?:private\s+|protected\s+)?(?:@\[[^\]]*\]\s*)?(theorem|lemma)\s+(\S+)")?;
    let boundary = re!(
        r"(?m)^(?:@\[|private\s|protected\s|noncomputable\s|theorem\s|lemma\s|def\s|abbrev\s|structure\s|inductive\s|class\s|instance\b|example\b|namespace\s|end\b|section\b|open\s|variable\b|set_option\s|#|attribute\s|macro\b|syntax\b|notation\b|universe\s)"
    )?;
    for text in texts.values() {
        for m in decl.find_iter(text) {
            let end = boundary.find_at(text, m.end()).map_or(text.len(), |x| x.start());
            let (binders, stmt, _) = split_statement(&text[m.end()..end]);
            let name = text[m.start()..m.end()]
                .split_whitespace()
                .nth(1)
                .unwrap_or("")
                .split('.')
                .next_back()
                .unwrap_or("")
                .to_string();
            index
                .entry(name)
                .or_default()
                .insert((ws_norm(&binders), ws_norm(&stmt)));
        }
    }
    let mut out = BTreeMap::new();
    for (f, text) in texts {
        let hits = theatre_in_file(&text, &index, &uses)?;
        if !hits.is_empty() {
            out.insert(f, hits);
        }
    }
    Ok(out)
}

// --- lean_declaration_stats --------------------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DeclCount {
    pub theorem: usize,
    pub lemma: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub total: Option<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AxiomRow {
    pub file: String,
    pub line: usize,
    pub name: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanDeclarationStats {
    pub repo: String,
    pub lake_roots_count: usize,
    pub lake_roots: Vec<String>,
    pub roots_only: DeclCount,
    pub all_lean_glob: DeclCount,
    pub per_root: BTreeMap<String, DeclCount>,
    pub missing_root_files: Vec<String>,
    pub axioms: Vec<AxiomRow>,
}

fn parse_lake_package_name(lakefile_text: &str) -> Option<String> {
    re!(r"(?m)^package\s+«?([\w-]+)»?")
        .ok()?
        .captures(lakefile_text)
        .and_then(|c| c.get(1).map(|m| m.as_str().to_string()))
}

fn snapshot_repo_name(root: &Path, lakefile_text: &str) -> String {
    parse_lake_package_name(lakefile_text).unwrap_or_else(|| {
        root.file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("repo")
            .to_string()
    })
}

fn parse_lake_roots(lakefile_text: &str) -> CensusResult<Vec<String>> {
    let mut i = lakefile_text.find("lean_lib «UMST» where");
    if i.is_none() {
        i = lakefile_text.find("lean_lib");
    }
    let i = i.ok_or(CensusFault::Lakefile {
        detail: "lean_lib not found in lakefile.lean".to_string(),
    })?;
    let sub = &lakefile_text[i..];
    let key = "roots := #[";
    let j = sub.find(key).ok_or(CensusFault::Lakefile {
        detail: "roots := #[ not found after lean_lib".to_string(),
    })?;
    let start = j + key.len() - 1;
    let bytes = sub.as_bytes();
    let mut depth = 0i32;
    let mut k = start;
    while k < bytes.len() {
        let c = bytes[k] as char;
        if c == '[' {
            depth += 1;
        } else if c == ']' {
            depth -= 1;
            if depth == 0 {
                let body = &sub[start + 1..k];
                let names: Vec<String> = re!(r"`([A-Za-z][A-Za-z0-9_.]*)")?
                    .captures_iter(body)
                    .filter_map(|c| c.get(1).map(|m| m.as_str().to_string()))
                    .collect();
                return Ok(names);
            }
        }
        k += 1;
    }
    Err(CensusFault::Lakefile {
        detail: "unclosed roots array".to_string(),
    })
}

fn count_declarations_line_start(text: &str) -> (usize, usize) {
    let mut t = 0usize;
    let mut l = 0usize;
    for line in text.lines() {
        if line.starts_with("theorem ") {
            t += 1;
        } else if line.starts_with("lemma ") {
            l += 1;
        }
    }
    (t, l)
}

fn find_axioms(lean_dir: &Path) -> CensusResult<Vec<AxiomRow>> {
    let mut out = Vec::new();
    let mut paths: Vec<PathBuf> = Vec::new();
    collect_lean_files(lean_dir, &mut paths)?;
    paths.sort();
    for p in paths {
        if p.file_name().and_then(|s| s.to_str()) == Some("lakefile.lean") {
            continue;
        }
        let text = read_utf8_result(&p)?;
        for (lineno, line) in text.lines().enumerate() {
            if line.starts_with("axiom ") {
                let name = re!(r"axiom\s+(\S+)")?
                    .captures(line)
                    .and_then(|c| c.get(1).map(|m| m.as_str().to_string()))
                    .unwrap_or_else(|| line.to_string());
                out.push(AxiomRow {
                    file: p
                        .file_name()
                        .and_then(|s| s.to_str())
                        .unwrap_or("")
                        .to_string(),
                    line: lineno + 1,
                    name,
                });
            }
        }
    }
    Ok(out)
}

fn collect_lean_files(dir: &Path, out: &mut Vec<PathBuf>) -> CensusResult<()> {
    let entries = fs::read_dir(dir).map_err(|e| CensusFault::Unreadable {
        path: dir.display().to_string(),
        detail: e.to_string(),
    })?;
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            if path.file_name().and_then(|s| s.to_str()) == Some(".lake") {
                continue;
            }
            collect_lean_files(&path, out)?;
        } else if path.extension().and_then(|s| s.to_str()) == Some("lean") {
            out.push(path);
        }
    }
    Ok(())
}

/// Lean declaration statistics for `root` (umst-formal checkout).
pub fn collect_lean_declaration_stats(root: &Path) -> CensusResult<LeanDeclarationStats> {
    let lean = root.join("Lean");
    let lakefile = lean.join("lakefile.lean");
    if !lakefile.is_file() {
        return Err(CensusFault::Missing {
            path: lakefile.display().to_string(),
        });
    }
    let lakefile_text = read_utf8_result(&lakefile)?;
    let roots = parse_lake_roots(&lakefile_text)?;
    let mut per_root = BTreeMap::new();
    let mut rt = 0usize;
    let mut rl = 0usize;
    let mut missing = Vec::new();
    for name in &roots {
        let rel = name.replace('.', "/") + ".lean";
        let f = lean.join(&rel);
        if !f.is_file() {
            missing.push(name.clone());
            continue;
        }
        let text = read_utf8_result(&f)?;
        let (t, l) = count_declarations_line_start(&text);
        per_root.insert(name.clone(), DeclCount {
            theorem: t,
            lemma: l,
            total: None,
        });
        rt += t;
        rl += l;
    }
    let mut all_t = 0usize;
    let mut all_l = 0usize;
    let mut paths = Vec::new();
    collect_lean_files(&lean, &mut paths)?;
    for p in paths {
        if p.file_name().and_then(|s| s.to_str()) == Some("lakefile.lean") {
            continue;
        }
        let text = read_utf8_result(&p)?;
        let (t, l) = count_declarations_line_start(&text);
        all_t += t;
        all_l += l;
    }
    let axioms = find_axioms(&lean)?;
    Ok(LeanDeclarationStats {
        repo: snapshot_repo_name(root, &lakefile_text),
        lake_roots_count: roots.len(),
        lake_roots: roots,
        roots_only: DeclCount {
            theorem: rt,
            lemma: rl,
            total: Some(rt + rl),
        },
        all_lean_glob: DeclCount {
            theorem: all_t,
            lemma: all_l,
            total: Some(all_t + all_l),
        },
        per_root,
        missing_root_files: missing,
        axioms,
    })
}

pub fn verify_lean_snapshot(expected_path: &Path, got: &LeanDeclarationStats) -> Vec<String> {
    let Ok(text) = fs::read_to_string(expected_path) else {
        return vec![format!("missing snapshot {}", expected_path.display())];
    };
    let Ok(expected): Result<LeanDeclarationStats, _> = serde_json::from_str(&text) else {
        return vec!["expected snapshot JSON parse failed".to_string()];
    };
    let mut errors = Vec::new();
    if expected.repo != got.repo {
        errors.push("drift in repo".to_string());
    }
    if expected.lake_roots_count != got.lake_roots_count {
        errors.push("drift in lake_roots_count".to_string());
    }
    if expected.lake_roots != got.lake_roots {
        errors.push("drift in lake_roots".to_string());
    }
    if expected.roots_only != got.roots_only {
        errors.push("drift in roots_only".to_string());
    }
    if expected.all_lean_glob != got.all_lean_glob {
        errors.push("drift in all_lean_glob".to_string());
    }
    if expected.per_root != got.per_root {
        errors.push("drift in per_root".to_string());
    }
    if !got.missing_root_files.is_empty() {
        errors.push(format!(
            "missing root files: {:?}",
            got.missing_root_files
        ));
    }
    errors
}

const RENAMED_CHECKOUT_DIRNAME: &str = "tyto-worktree-alias-not-package-name";

pub fn verify_renamed_checkout_snapshot(
    source_root: &Path,
    expected_path: &Path,
) -> CensusResult<Vec<String>> {
    let scratch = tempfile_dir()?;
    let alias = scratch.join(RENAMED_CHECKOUT_DIRNAME);
    verify_renamed_checkout_in(&alias, source_root, expected_path)
}

fn tempfile_dir() -> CensusResult<PathBuf> {
    let base = std::env::temp_dir().join(format!(
        "lean-snapshot-repo-name-{}-{}",
        std::process::id(),
        Utc::now()
            .timestamp_nanos_opt()
            .ok_or(CensusFault::Command {
                detail: "timestamp_nanos_opt unavailable".to_string(),
            })?
    ));
    fs::create_dir_all(&base).map_err(|e| CensusFault::Command {
        detail: e.to_string(),
    })?;
    Ok(base)
}

fn copy_dir_ignore_lake(src: &Path, dst: &Path) -> CensusResult<()> {
    fs::create_dir_all(dst).map_err(|e| CensusFault::Command {
        detail: e.to_string(),
    })?;
    for entry in fs::read_dir(src).map_err(|e| CensusFault::Command {
        detail: e.to_string(),
    })? {
        let entry = entry.map_err(|e| CensusFault::Command {
            detail: e.to_string(),
        })?;
        let name = entry.file_name();
        if name == ".lake" {
            continue;
        }
        let from = entry.path();
        let to = dst.join(name);
        if from.is_dir() {
            copy_dir_ignore_lake(&from, &to)?;
        } else {
            fs::copy(&from, &to).map_err(|e| CensusFault::Command {
                detail: e.to_string(),
            })?;
        }
    }
    Ok(())
}

fn verify_renamed_checkout_in(
    alias_root: &Path,
    source_root: &Path,
    expected_path: &Path,
) -> CensusResult<Vec<String>> {
    let mut errors = Vec::new();
    let lakefile = source_root.join("Lean/lakefile.lean");
    let lake_text = read_utf8_result(&lakefile)?;
    let pkg = snapshot_repo_name(source_root, &lake_text);
    if alias_root.file_name().and_then(|s| s.to_str()) == Some(pkg.as_str()) {
        errors.push(
            "renamed checkout fixture directory name must differ from Lake package name".to_string(),
        );
        return Ok(errors);
    }
    if alias_root.exists() {
        fs::remove_dir_all(alias_root).map_err(|e| CensusFault::Command {
            detail: e.to_string(),
        })?;
    }
    fs::create_dir_all(alias_root).map_err(|e| CensusFault::Command {
        detail: e.to_string(),
    })?;
    copy_dir_ignore_lake(&source_root.join("Lean"), &alias_root.join("Lean"))?;
    fs::create_dir_all(alias_root.join("scripts")).map_err(|e| CensusFault::Command {
        detail: e.to_string(),
    })?;
    fs::copy(
        source_root.join("scripts/lean_declaration_stats.py"),
        alias_root.join("scripts/lean_declaration_stats.py"),
    )
    .map_err(|e| CensusFault::Command {
        detail: e.to_string(),
    })?;
    let proc = Command::new("python3")
        .args(["scripts/lean_declaration_stats.py", "--json"])
        .current_dir(alias_root)
        .output()
        .map_err(|e| CensusFault::Command {
            detail: e.to_string(),
        })?;
    if !proc.status.success() {
        let msg = String::from_utf8_lossy(&proc.stderr);
        let out = String::from_utf8_lossy(&proc.stdout);
        errors.push(format!(
            "renamed checkout stats failed: {}",
            if msg.trim().is_empty() {
                out.trim()
            } else {
                msg.trim()
            }
        ));
        return Ok(errors);
    }
    let regenerated: LeanDeclarationStats = serde_json::from_slice(&proc.stdout).map_err(|e| {
        CensusFault::Json {
            detail: format!("renamed checkout stats JSON: {e}"),
        }
    })?;
    let expected_text = read_utf8_result(expected_path)?;
    let expected: LeanDeclarationStats = serde_json::from_str(&expected_text).map_err(|e| {
        CensusFault::Json {
            detail: e.to_string(),
        }
    })?;
    if regenerated != expected {
        errors.push(
            "renamed checkout snapshot differs from expected_lean_declaration_snapshot.json"
                .to_string(),
        );
    }
    Ok(errors)
}

// --- formal_gaps -------------------------------------------------------------------------------------------------

fn strip_line_comment(line: &str, lang: &str) -> String {
    match lang {
        "lean" | "agda" => {
            if line.trim().starts_with("--") {
                String::new()
            } else {
                line.split("--").next().unwrap_or(line).to_string()
            }
        }
        "coq" | "v" => line.split("(*").next().unwrap_or(line).to_string(),
        _ => line.to_string(),
    }
}

fn iter_sources(root: &Path, suffix: &str, skip: &[&str]) -> CensusResult<Vec<PathBuf>> {
    let skip_set: HashSet<&str> = skip.iter().copied().collect();
    let mut out = Vec::new();
    fn walk(
        dir: &Path,
        suffix: &str,
        skip_set: &HashSet<&str>,
        out: &mut Vec<PathBuf>,
    ) -> CensusResult<()> {
        for entry in fs::read_dir(dir).map_err(|e| CensusFault::Unreadable {
            path: dir.display().to_string(),
            detail: e.to_string(),
        })? {
            let entry = entry.map_err(|e| CensusFault::Unreadable {
                path: dir.display().to_string(),
                detail: e.to_string(),
            })?;
            let path = entry.path();
            if path.is_dir() {
                if skip_set.contains(path.file_name().and_then(|s| s.to_str()).unwrap_or("")) {
                    continue;
                }
                walk(&path, suffix, skip_set, out)?;
            } else if path.extension().and_then(|s| s.to_str()) == Some(suffix.trim_start_matches('.')) {
                if path
                    .components()
                    .any(|c| skip_set.contains(c.as_os_str().to_str().unwrap_or("")))
                {
                    continue;
                }
                out.push(path);
            }
        }
        Ok(())
    }
    walk(root, suffix, &skip_set, &mut out)?;
    out.sort();
    Ok(out)
}

fn classify_native_decide(_rel: &str, context: &str) -> (String, String) {
    let name_match = re!(r"(theorem|lemma|def)\s+(\w+)|(\w+)\s*=\s*true\s*:=")
        .ok()
        .and_then(|r| r.captures(context));
    let mut name = String::new();
    if let Some(m) = name_match {
        name = m
            .get(2)
            .or_else(|| m.get(3))
            .map(|g| g.as_str())
            .unwrap_or("")
            .to_string();
    }
    let lower = format!("{name} {context}").to_lowercase().replace('_', "");
    if lower.contains("latticescaffold") {
        return (
            "trust_extension_lattice_scaffold".to_string(),
            "Finite ChemConstants scaffold equality; kernel reduction via native_decide until Decidable instance lands.".to_string(),
        );
    }
    if lower.contains("conservationhonest") {
        return (
            "trust_extension_conservation_honest".to_string(),
            "Registry row conservation checked by compiler reduction on closed boolean certificate.".to_string(),
        );
    }
    if lower.contains("conservationaxiom") {
        return (
            "trust_extension_conservation_axiom".to_string(),
            "Axiom-shaped conservation flag materialized as native_decide certificate pending proof refactor.".to_string(),
        );
    }
    if lower.contains("every_z_in") || lower.contains("iupac") {
        return (
            "trust_extension_table_census".to_string(),
            "Periodic-table membership census; feasible with decide after finset enumeration.".to_string(),
        );
    }
    (
        "trust_extension_native_decide".to_string(),
        "Lean.ofReduceBool trust extension; keep listed until replaced by decide/norm_num or Decidable proof.".to_string(),
    )
}

fn scan_lean_native_decide(lean_root: &Path, repo_root: &Path) -> CensusResult<Vec<Value>> {
    let native = re!(r"\bnative_decide\b")?;
    let mut rows = Vec::new();
    for path in iter_sources(lean_root, ".lean", &[".lake", "build"])? {
        let rel = path
            .strip_prefix(repo_root)
            .map(|p| p.to_string_lossy().replace('\\', "/"))
            .unwrap_or_else(|_| path.display().to_string());
        let text = read_utf8_result(&path)?;
        let lines: Vec<&str> = text.lines().collect();
        for (i, raw) in lines.iter().enumerate() {
            let line = strip_line_comment(raw, "lean");
            if !native.is_match(&line) {
                continue;
            }
            let mut ctx = line.clone();
            if !ctx.contains("theorem") && !ctx.contains("lemma") {
                let start = i.saturating_sub(4);
                let end = (i + 1).min(lines.len());
                ctx = lines[start..end].join(" ");
            }
            let (kind, reason) = classify_native_decide(&rel, &ctx);
            let snippet: String = line.trim().chars().take(240).collect();
            rows.push(json!({
                "path": rel,
                "line": i + 1,
                "kind": kind,
                "reason": reason,
                "snippet": snippet,
            }));
        }
    }
    Ok(rows)
}

fn scan_coq_gaps(coq_root: &Path, repo_root: &Path) -> CensusResult<Value> {
    let mut axioms = Vec::new();
    let mut parameters = Vec::new();
    for path in iter_sources(coq_root, ".v", &[".coq-native"])? {
        let rel = path
            .strip_prefix(repo_root)
            .map(|p| p.to_string_lossy().replace('\\', "/"))
            .unwrap_or_else(|_| path.display().to_string());
        let text = read_utf8_result(&path)?;
        for (i, raw) in text.lines().enumerate() {
            let line = strip_line_comment(raw, "coq");
            if let Some(m) = re!(r"^\s*Axiom\s+(\w+)")?.captures(&line) {
                axioms.push(json!({
                    "path": rel,
                    "line": (i + 1).to_string(),
                    "name": m.get(1).map(|g| g.as_str()).unwrap_or(""),
                }));
            }
            if let Some(m) = re!(r"^\s*Parameter\s+(\w+)")?.captures(&line) {
                parameters.push(json!({
                    "path": rel,
                    "line": (i + 1).to_string(),
                    "name": m.get(1).map(|g| g.as_str()).unwrap_or(""),
                }));
            }
        }
    }
    Ok(json!({
        "axiom_count": axioms.len(),
        "parameter_count": parameters.len(),
        "axioms": axioms,
        "parameters": parameters,
    }))
}

fn scan_agda_gaps(agda_root: &Path, repo_root: &Path) -> CensusResult<Value> {
    let mut blocks = Vec::new();
    for path in iter_sources(agda_root, ".agda", &[".agda-lib"])? {
        let rel = path
            .strip_prefix(repo_root)
            .map(|p| p.to_string_lossy().replace('\\', "/"))
            .unwrap_or_else(|_| path.display().to_string());
        let text = read_utf8_result(&path)?;
        let lines: Vec<&str> = text.lines().collect();
        let mut i = 0usize;
        while i < lines.len() {
            let line = strip_line_comment(lines[i], "agda");
            if re!(r"^\s*postulate\b")?.is_match(&line) {
                let start = i + 1;
                let mut names = Vec::new();
                let mut j = i + 1;
                while j < lines.len() {
                    let chunk = strip_line_comment(lines[j], "agda");
                    let chunk = chunk.trim();
                    if chunk.is_empty() {
                        j += 1;
                        continue;
                    }
                    if chunk.starts_with("postulate") {
                        break;
                    }
                    if chunk.starts_with("module ")
                        || chunk.starts_with("record ")
                        || chunk.starts_with("data ")
                    {
                        break;
                    }
                    if let Some(m) = re!(r"(\S+)\s*:")?.captures(chunk) {
                        names.push(m.get(1).map(|g| g.as_str()).unwrap_or("").to_string());
                    }
                    j += 1;
                }
                blocks.push(json!({
                    "path": rel,
                    "line": start,
                    "names": names,
                }));
            }
            i += 1;
        }
    }
    Ok(json!({
        "postulate_block_count": blocks.len(),
        "blocks": blocks,
    }))
}

/// Formal gaps inventory for umst-formal-double-slit at `ds_root`.
pub fn build_formal_gaps_inventory(ds_root: &Path) -> CensusResult<Value> {
    let repo_root = workspace_root_from_double_slit(ds_root);
    let lean_root = ds_root.join("Lean");
    let coq_root = ds_root.join("Coq");
    let agda_root = ds_root.join("Agda");
    let native = scan_lean_native_decide(&lean_root, &repo_root)?;
    let coq = scan_coq_gaps(&coq_root, &repo_root)?;
    let agda = scan_agda_gaps(&agda_root, &repo_root)?;
    let coq_axioms = json_u64_field(&coq["axiom_count"], "coq.axiom_count")? as usize;
    let coq_parameters = json_u64_field(&coq["parameter_count"], "coq.parameter_count")? as usize;
    let agda_blocks =
        json_u64_field(&agda["postulate_block_count"], "agda.postulate_block_count")? as usize;
    let generated_at = Utc::now()
        .to_rfc3339_opts(SecondsFormat::Secs, true)
        .replace("+00:00", "Z");
    Ok(json!({
        "schema": "formal_gaps_v1",
        "project": "umst-formal-double-slit",
        "generated_at": generated_at,
        "physics_green": false,
        "census": {
            "coq_axioms": coq_axioms,
            "coq_parameters": coq_parameters,
            "agda_postulate_blocks": agda_blocks,
            "lean_native_decide_sites": native.len(),
        },
        "coq": coq,
        "agda": agda,
        "lean_native_decide": native,
        "non_claim": "Inventory only — listed gaps remain trust extensions until replaced; physics_green false",
    }))
}

pub fn check_formal_gaps_inventory(inv: &Value, ds_root: &Path) -> CensusResult<()> {
    let live = build_formal_gaps_inventory(ds_root)?;
    let c_live = live.get("census").ok_or(CensusFault::GapsCheck {
        detail: "live census missing".to_string(),
    })?;
    let c_inv = inv.get("census").ok_or(CensusFault::GapsCheck {
        detail: "inventory census missing".to_string(),
    })?;
    if let Some(obj) = c_live.as_object() {
        for (key, val) in obj {
            if c_inv.get(key) != Some(val) {
                return Err(CensusFault::GapsCheck {
                    detail: format!(
                        "census mismatch on {key}: live={val} inventory={}",
                        c_inv.get(key).unwrap_or(&Value::Null)
                    ),
                });
            }
        }
    }
    let inv_rows = inv.get("lean_native_decide").and_then(|v| v.as_array()).map_or(0, |a| a.len());
    let live_rows = live
        .get("lean_native_decide")
        .and_then(|v| v.as_array())
        .map_or(0, |a| a.len());
    if inv_rows != live_rows {
        return Err(CensusFault::GapsCheck {
            detail: "lean_native_decide row count stale".to_string(),
        });
    }
    Ok(())
}

// --- lean_decl_stats ---------------------------------------------------------------------------------------------

/// Heuristic Lean declaration line counts (`lean_decl_stats.py`).
pub fn lean_decl_stats_scan(lean_root: &Path) -> CensusResult<(BTreeMap<String, usize>, usize)> {
    if !lean_root.is_dir() {
        return Err(CensusFault::NotDirectory {
            path: lean_root.display().to_string(),
        });
    }
    let patterns: [(&str, &str); 10] = [
        ("theorem", r"^\s*(private\s+|protected\s+|noncomputable\s+)*theorem\s+\w"),
        ("lemma", r"^\s*(private\s+|protected\s+|noncomputable\s+)*lemma\s+\w"),
        ("def", r"^\s*(private\s+|protected\s+|noncomputable\s+)*def\s+\w"),
        ("abbrev", r"^\s*(private\s+|protected\s+)*abbrev\s+\w"),
        ("instance", r"^\s*(private\s+|protected\s+)*instance\s"),
        ("axiom", r"^\s*axiom\s+\w"),
        ("opaque", r"^\s*(private\s+|protected\s+)*opaque\s+\w"),
        ("inductive", r"^\s*(private\s+|protected\s+)*inductive\s+\w"),
        ("structure", r"^\s*(private\s+|protected\s+)*structure\s+\w"),
        ("class", r"^\s*(private\s+|protected\s+)*class\s+\w"),
    ];
    let mut compiled = Vec::new();
    for (name, pat) in patterns {
        compiled.push((name, compile_re(pat)?));
    }
    let mut paths = Vec::new();
    collect_lean_files_skip(&lean_root, &[".lake", "build"], &mut paths)?;
    paths.sort();
    let mut total = BTreeMap::new();
    let mut nfiles = 0usize;
    for f in paths {
        nfiles += 1;
        let text = read_utf8_result(&f)?;
        for line in text.lines() {
            let s = line.trim();
            if s.is_empty() || s.starts_with("--") {
                continue;
            }
            for (name, pat) in &compiled {
                if pat.is_match(line) {
                    *total.entry((*name).to_string()).or_insert(0) += 1;
                    break;
                }
            }
        }
    }
    Ok((total, nfiles))
}

fn collect_lean_files_skip(dir: &Path, skip: &[&str], out: &mut Vec<PathBuf>) -> CensusResult<()> {
    let skip_set: HashSet<&str> = skip.iter().copied().collect();
    for entry in fs::read_dir(dir).map_err(|e| CensusFault::Unreadable {
        path: dir.display().to_string(),
        detail: e.to_string(),
    })? {
        let entry = entry.map_err(|e| CensusFault::Unreadable {
            path: dir.display().to_string(),
            detail: e.to_string(),
        })?;
        let path = entry.path();
        if path.is_dir() {
            if skip_set.contains(path.file_name().and_then(|s| s.to_str()).unwrap_or("")) {
                continue;
            }
            collect_lean_files_skip(&path, skip, out)?;
        } else if path.extension().and_then(|s| s.to_str()) == Some("lean") {
            out.push(path);
        }
    }
    Ok(())
}

pub fn lean_decl_stats_markdown(lean_root: &Path, counts: &BTreeMap<String, usize>, nfiles: usize) -> String {
    let root_display = lean_root
        .strip_prefix(std::env::current_dir().unwrap_or_else(|_| PathBuf::from(".")))
        .map(|p| p.to_string_lossy().replace('\\', "/"))
        .unwrap_or_else(|_| lean_root.file_name().and_then(|s| s.to_str()).unwrap_or("Lean").to_string());
    let mut lines = vec![
        format!("- **Lean root:** `{root_display}`"),
        format!("- **`.lean` files scanned:** {nfiles} (`.lake` excluded)"),
    ];
    for k in counts.keys() {
        lines.push(format!("- **`{k}` (line-start heuristic):** {}", counts[k]));
    }
    let sum: usize = counts.values().sum();
    lines.push(format!("- **Sum of above kinds:** {sum}"));
    lines.join("\n")
}

// --- command dispatch --------------------------------------------------------------------------------------------

/// Printed output and exit code of a census bin.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CommandOutput {
    pub code: i32,
    pub stdout: String,
    pub stderr: String,
}

impl CommandOutput {
    fn ok(stdout: String) -> Self {
        Self {
            code: 0,
            stdout,
            stderr: String::new(),
        }
    }
    fn err(code: i32, stderr: String) -> Self {
        Self {
            code,
            stdout: String::new(),
            stderr,
        }
    }
}

fn census_repo(cwd: &Path) -> PathBuf {
    if cwd.join("Lean/lakefile.lean").is_file() {
        cwd.to_path_buf()
    } else {
        formal_root()
    }
}

fn double_slit_root(cwd: &Path) -> PathBuf {
    if cwd.join("Lean").is_dir() && cwd.join("scripts/formal_gaps.py").is_file() {
        cwd.to_path_buf()
    } else {
        formal_root()
            .parent()
            .map(|p| p.join("umst-formal-double-slit"))
            .unwrap_or_else(|| cwd.to_path_buf())
    }
}

fn index_of_flag(args: &[String], flag: &str) -> Option<usize> {
    args.iter().position(|a| a == flag)
}

/// `formal_census` bin entry.
pub fn run_formal_census(args: &[String], cwd: &Path) -> CommandOutput {
    let root = census_repo(cwd);
    let census = match measure_formal_census(&root) {
        Ok(c) => c,
        Err(e) => return CommandOutput::err(1, format!("{e}\n")),
    };
    if index_of_flag(args, "--json").is_some() {
        return match formal_census_to_json(&census).and_then(|v| {
            serde_json::to_string_pretty(&v).map_err(|e| CensusFault::Json {
                detail: e.to_string(),
            })
        }) {
            Ok(s) => CommandOutput::ok(format!("{s}\n")),
            Err(e) => CommandOutput::err(1, format!("{e}\n")),
        };
    }
    if let Some(i) = index_of_flag(args, "--write") {
        let readme = match args.get(i + 1) {
            Some(p) => p.as_str(),
            None => return CommandOutput::err(1, "usage: --write README.md\n".to_string()),
        };
        let text = match read_utf8_result(&root.join(readme)) {
            Ok(t) => t,
            Err(e) => return CommandOutput::err(1, format!("{e}\n")),
        };
        let table = formal_census_markdown(&census);
        let Some(new) = replace_census_block(&text, &table) else {
            return CommandOutput::err(1, format!("FAIL: {readme} has no census block\n"));
        };
        if let Err(e) = write_utf8(&root.join(readme), &new) {
            return CommandOutput::err(1, format!("{e}\n"));
        }
        return CommandOutput::ok(format!("wrote the census block of {readme}\n"));
    }
    if let Some(i) = index_of_flag(args, "--check") {
        let readme = match args.get(i + 1) {
            Some(p) => p.as_str(),
            None => return CommandOutput::err(1, "usage: --check README.md\n".to_string()),
        };
        let text = match read_utf8_result(&root.join(readme)) {
            Ok(t) => t,
            Err(e) => return CommandOutput::err(1, format!("{e}\n")),
        };
        let Some(block) = extract_census_block(&text) else {
            return CommandOutput::err(1, format!("FAIL: {readme} has no census block\n"));
        };
        let table = formal_census_markdown(&census);
        if block != table.trim() {
            let mut err = format!(
                "FAIL: {readme} census block is stale; regenerate with scripts/formal_census.py --markdown\n"
            );
            err.push_str(&table);
            err.push('\n');
            return CommandOutput::err(1, err);
        }
        return CommandOutput::ok(format!("OK: {readme} census matches the measurement\n"));
    }
    CommandOutput::ok(format!("{}\n", formal_census_markdown(&census)))
}

/// `theatre_census` bin entry.
pub fn run_theatre_census(args: &[String], cwd: &Path) -> CommandOutput {
    let root = census_repo(cwd);
    let census = match measure_theatre_census(&root) {
        Ok(c) => c,
        Err(e) => return CommandOutput::err(1, format!("{e}\n")),
    };
    let total: usize = census.values().map(|v| v.len()).sum();
    if index_of_flag(args, "--json").is_some() {
        let mut obj = Map::new();
        for (f, v) in census {
            let rows: Vec<Value> = v
                .into_iter()
                .map(|(name, line, statement)| {
                    json!({"name": name, "line": line, "statement": statement})
                })
                .collect();
            obj.insert(f, Value::Array(rows));
        }
        let s = serde_json::to_string_pretty(&Value::Object(obj)).unwrap_or_else(|e| e.to_string());
        return CommandOutput::ok(format!("{s}\n"));
    }
    if let Some(i) = index_of_flag(args, "--check") {
        let bound: i64 = match args.get(i + 1).and_then(|s| s.parse().ok()) {
            Some(b) => b,
            None => return CommandOutput::err(1, "usage: --check N\n".to_string()),
        };
        if (total as i64) > bound {
            return CommandOutput::err(
                1,
                format!(
                    "FAIL: {total} theatre declarations (bound {bound}); scripts/theatre_census.py --json lists them\n"
                ),
            );
        }
        return CommandOutput::ok(format!("OK: {total} theatre declarations (bound {bound})\n"));
    }
    let mut by_dir: BTreeMap<String, usize> = BTreeMap::new();
    for (f, v) in &census {
        let parts: Vec<&str> = f.split('/').collect();
        let dir = if parts.len() >= 2 {
            parts[1..parts.len() - 1].join("/")
        } else {
            ".".to_string()
        };
        let key = if dir.is_empty() { ".".to_string() } else { dir };
        *by_dir.entry(key).or_insert(0) += v.len();
    }
    let mut lines = Vec::new();
    let mut dirs: Vec<_> = by_dir.into_iter().collect();
    dirs.sort_by(|a, b| b.1.cmp(&a.1));
    for (d, n) in dirs {
        lines.push(format!("{n:6}  {d}"));
    }
    lines.push(format!("{total:6}  total"));
    CommandOutput::ok(format!("{}\n", lines.join("\n")))
}

/// `lean_declaration_stats` bin entry.
pub fn run_lean_declaration_stats(args: &[String], cwd: &Path) -> CommandOutput {
    let root = census_repo(cwd);
    let data = match collect_lean_declaration_stats(&root) {
        Ok(d) => d,
        Err(e) => return CommandOutput::err(1, format!("error: {e}\n")),
    };
    let verify = index_of_flag(args, "--verify-snapshot")
        .or_else(|| index_of_flag(args, "--check"));
    if let Some(i) = verify {
        let snap = match args.get(i + 1) {
            Some(p) => root.join(p),
            None => return CommandOutput::err(1, "usage: --verify-snapshot PATH\n".to_string()),
        };
        if !snap.is_file() {
            return CommandOutput::err(1, format!("error: missing snapshot {}\n", snap.display()));
        }
        let mut errors = verify_lean_snapshot(&snap, &data);
        match verify_renamed_checkout_snapshot(&root, &snap) {
            Ok(mut e) => errors.append(&mut e),
            Err(e) => errors.push(e.to_string()),
        }
        if !errors.is_empty() {
            let mut err = String::new();
            for e in errors {
                err.push_str(&format!("FAIL: {e}\n"));
            }
            return CommandOutput::err(1, err);
        }
        let all_total = match census_count_total(data.all_lean_glob.total, "all_lean_glob.total") {
            Ok(t) => t,
            Err(e) => return CommandOutput::err(1, format!("error: {e}\n")),
        };
        return CommandOutput::ok(format!(
            "OK: snapshot matches ({} all-Lean declarations); repo={:?}; renamed-checkout byte parity\n",
            all_total,
            data.repo
        ));
    }
    if index_of_flag(args, "--json").is_some() {
        let code = if data.missing_root_files.is_empty() { 0 } else { 1 };
        let s = match serde_json::to_string_pretty(&data) {
            Ok(x) => x,
            Err(e) => return CommandOutput::err(1, format!("{e}\n")),
        };
        return CommandOutput {
            code,
            stdout: format!("{s}\n"),
            stderr: String::new(),
        };
    }
    let mut out = format!(
        "Repository: {} (Lake package; checkout dir {})\nLake roots: {} modules\n",
        data.repo,
        root.file_name().and_then(|s| s.to_str()).unwrap_or(""),
        data.lake_roots_count
    );
    if !data.missing_root_files.is_empty() {
        out.push_str(&format!(
            "WARNING missing .lean files for roots: {:?}\n",
            data.missing_root_files
        ));
    }
    let roots_total = match census_count_total(data.roots_only.total, "roots_only.total") {
        Ok(t) => t,
        Err(e) => return CommandOutput::err(1, format!("error: {e}\n")),
    };
    let all_total = match census_count_total(data.all_lean_glob.total, "all_lean_glob.total") {
        Ok(t) => t,
        Err(e) => return CommandOutput::err(1, format!("error: {e}\n")),
    };
    out.push_str(&format!(
        "Roots-only:  {} theorem, {} lemma, total {}\nAll Lean/*:  {} theorem, {} lemma, total {}\nAxioms (^axiom ):\n",
        data.roots_only.theorem,
        data.roots_only.lemma,
        roots_total,
        data.all_lean_glob.theorem,
        data.all_lean_glob.lemma,
        all_total,
    ));
    for a in &data.axioms {
        out.push_str(&format!("  {}:{}  {}\n", a.file, a.line, a.name));
    }
    out.push_str("\nPer-root (theorem / lemma):\n");
    for name in &data.lake_roots {
        if let Some(pr) = data.per_root.get(name) {
            out.push_str(&format!("  {name}: {} / {}\n", pr.theorem, pr.lemma));
        } else {
            out.push_str(&format!("  {name}: MISSING FILE\n"));
        }
    }
    let code = if data.missing_root_files.is_empty() { 0 } else { 1 };
    CommandOutput {
        code,
        stdout: out,
        stderr: String::new(),
    }
}

fn lean_native_decide_sites_count(inv: &Value) -> CensusResult<u64> {
    let census = inv.get("census").ok_or(CensusFault::Json {
        detail: "missing census".to_string(),
    })?;
    json_u64_field(
        census
            .get("lean_native_decide_sites")
            .ok_or(CensusFault::Json {
                detail: "missing census.lean_native_decide_sites".to_string(),
            })?,
        "census.lean_native_decide_sites",
    )
}

/// `formal_gaps` bin entry.
pub fn run_formal_gaps(args: &[String], cwd: &Path) -> CommandOutput {
    let ds = double_slit_root(cwd);
    let inv = match build_formal_gaps_inventory(&ds) {
        Ok(v) => v,
        Err(e) => return CommandOutput::err(1, format!("{e}\n")),
    };
    if let Some(i) = index_of_flag(args, "--check") {
        let path = match args.get(i + 1) {
            Some(p) => PathBuf::from(p),
            None => return CommandOutput::err(1, "usage: --check PATH\n".to_string()),
        };
        let text = match read_utf8_result(&path) {
            Ok(t) => t,
            Err(e) => return CommandOutput::err(1, format!("{e}\n")),
        };
        let stored: Value = match serde_json::from_str(&text) {
            Ok(v) => v,
            Err(e) => return CommandOutput::err(1, format!("{e}\n")),
        };
        if let Err(e) = check_formal_gaps_inventory(&stored, &ds) {
            return CommandOutput::err(1, format!("{e}\n"));
        }
        return CommandOutput::ok("formal_gaps: check OK\n".to_string());
    }
    if index_of_flag(args, "--stdout").is_some() {
        let s = match serde_json::to_string_pretty(&inv) {
            Ok(x) => x,
            Err(e) => return CommandOutput::err(1, format!("{e}\n")),
        };
        return CommandOutput::ok(format!("{s}\n"));
    }
    if let Some(i) = index_of_flag(args, "--emit") {
        let out = match args.get(i + 1) {
            Some(p) => PathBuf::from(p),
            None => workspace_root_from_double_slit(&ds).join("workspace/ops/analysis/formal/FORMAL_GAPS.json"),
        };
        let s = match serde_json::to_string_pretty(&inv) {
            Ok(x) => x,
            Err(e) => return CommandOutput::err(1, format!("{e}\n")),
        };
        if let Err(e) = write_utf8(&out, &format!("{s}\n")) {
            return CommandOutput::err(1, format!("{e}\n"));
        }
        let sites = match lean_native_decide_sites_count(&inv) {
            Ok(n) => n,
            Err(e) => return CommandOutput::err(1, format!("{e}\n")),
        };
        return CommandOutput::ok(format!("wrote {} ({sites} native_decide sites)\n", out.display()));
    }
    let default = workspace_root_from_double_slit(&ds).join("workspace/ops/analysis/formal/FORMAL_GAPS.json");
    let s = match serde_json::to_string_pretty(&inv) {
        Ok(x) => x,
        Err(e) => return CommandOutput::err(1, format!("{e}\n")),
    };
    if let Err(e) = write_utf8(&default, &format!("{s}\n")) {
        return CommandOutput::err(1, format!("{e}\n"));
    }
    let sites = match lean_native_decide_sites_count(&inv) {
        Ok(n) => n,
        Err(e) => return CommandOutput::err(1, format!("{e}\n")),
    };
    CommandOutput::ok(format!(
        "wrote {} ({sites} native_decide sites)\n",
        default.display()
    ))
}
