// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! `G8` (`135w`): Runtime Rust trait/fn signature vs. 4-language formal spec binding checker.
//!
//! Verifies that every `consumer: {crate, item}` declared across the `formal_parity.json`
//! statements (1,137+ statements across `umst-formal` and sibling formal repositories) resolves
//! to a real Rust item and that executable `fn` and `trait` signatures agree with their
//! 4-language formal declarations (`lean`, `coq`, `agda`, `haskell`). Missing bindings,
//! arity drift, kind mismatch, or trait-method drift are refused fail-closed.
//!
//! Composition:
//! - Types: [`RustItemKind`], [`FormalDeclKind`], and [`BindCheckFault`] are closed sums.
//! - Category: [`check_statement_binding`] is a pure total function whose fault lists concatenate
//!   monoidally across statements and manifests.
//! - Graph: zero new crate edges (uses only `std`, `serde_json`, and `crate::consumer`).
//! - Exact arithmetic: `usize` counts and exact arities only.
//! - Lambda calculus: all parsing and parity checks are pure; filesystem IO is confined to
//!   [`run_bind_check`] at the command edge.

use crate::consumer::Consumer;
use crate::{entry_of, CommandOutput, CommandRefusal, Entry, Json, LANGUAGES};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

/// Schema tag emitted by `formal-parity bind-check --json`.
pub const BIND_CHECK_SCHEMA: &str = "umst_formal_bind_check_v1";

/// Structural signature of a runtime Rust item extracted from source.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RustItemKind {
    /// A Rust function or method (`fn name(...) -> ...`).
    Fn {
        /// Number of non-`self` parameters.
        non_self_params: usize,
        /// Total parameters including `self` if present.
        total_params: usize,
        /// Whether the first parameter is a `self` receiver.
        has_self: bool,
        /// Whether an explicit non-unit return type (`-> T` where `T != ()`) is declared.
        has_return_type: bool,
        /// Whether the return type is a witness predicate (`bool` or `Result<...>`).
        returns_witness: bool,
    },
    /// A Rust trait (`trait Name { ... }`) with its required/provided method names.
    Trait {
        /// Sorted method names declared inside the trait body.
        methods: BTreeSet<String>,
    },
    /// A Rust data type (`struct`, `enum`, or `type` alias).
    Type,
    /// A Rust constant or static (`const` / `static`).
    Const,
}

/// Extracted Rust item signature.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RustItemSignature {
    /// Final identifier of the matched item.
    pub name: String,
    /// Extracted kind and structural signature.
    pub kind: RustItemKind,
}

/// Structural signature of a declaration in one of the 4 formal languages.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FormalDeclKind {
    /// An executable specification function (`def`, `Definition`, `Fixpoint`, or value function).
    Function {
        /// Number of explicit parameters.
        arity: usize,
        /// Whether the codomain is unit (`Unit`, `unit`, `⊤`, `()`).
        returns_unit: bool,
    },
    /// A logical proposition or theorem (`theorem`, `lemma`, `Theorem`, `Lemma`, `Prop`).
    PropOrTheorem,
    /// A record, structure, or inductive data type.
    RecordOrType,
    /// A typeclass (`class` / `Class`) with its declared operation names.
    TraitOrClass {
        /// Sorted operation names declared in the class body.
        methods: BTreeSet<String>,
    },
}

/// Extracted formal declaration signature for one language.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FormalDeclSig {
    /// Proof language (`lean`, `coq`, `agda`, `haskell`).
    pub lang: String,
    /// Declaration name from `formal_parity.json`.
    pub name: String,
    /// Extracted kind and signature.
    pub kind: FormalDeclKind,
}

/// Typed fail-closed refusal for `G8` signature & binding parity.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BindCheckFault {
    /// Target Rust crate directory could not be located in the workspace.
    MissingRustCrate {
        statement_id: String,
        krate: String,
    },
    /// Target Rust item (`fn`, `trait`, `struct`, `enum`, `type`, `const`) does not exist in the crate.
    MissingRustItem {
        statement_id: String,
        krate: String,
        item: String,
    },
    /// A 4-language formal declaration referenced by `formal_parity.json` is missing from its file.
    MissingFormalDecl {
        statement_id: String,
        lang: String,
        file: String,
        decl_name: String,
    },
    /// Two formal languages disagree on the explicit arity of an executable `Function` spec.
    FormalArityDrift {
        statement_id: String,
        lang_a: String,
        arity_a: usize,
        lang_b: String,
        arity_b: usize,
    },
    /// Runtime Rust `fn` arity does not match its formal specification arity.
    ArityDrift {
        statement_id: String,
        krate: String,
        item: String,
        formal_lang: String,
        formal_arity: usize,
        rust_non_self_params: usize,
        rust_total_params: usize,
    },
    /// Runtime Rust item kind conflicts with the formal declaration kind.
    KindMismatch {
        statement_id: String,
        krate: String,
        item: String,
        expected: String,
        found: String,
    },
    /// Runtime Rust `trait` is missing one or more methods required by the formal class/contract.
    TraitMethodDrift {
        statement_id: String,
        krate: String,
        item: String,
        missing_methods: Vec<String>,
    },
    /// Statement declares a Rust consumer item but zero 4-language formal specs were parsed.
    NoFormalSpec {
        statement_id: String,
        krate: String,
        item: String,
    },
}

impl fmt::Display for BindCheckFault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingRustCrate {
                statement_id,
                krate,
            } => write!(
                f,
                "{statement_id}: MissingRustCrate: crate '{krate}' not found in workspace"
            ),
            Self::MissingRustItem {
                statement_id,
                krate,
                item,
            } => write!(
                f,
                "{statement_id}: MissingRustItem: '{krate}::{item}' not found in crate sources"
            ),
            Self::MissingFormalDecl {
                statement_id,
                lang,
                file,
                decl_name,
            } => write!(
                f,
                "{statement_id}: MissingFormalDecl: {lang} '{decl_name}' not found in {file}"
            ),
            Self::FormalArityDrift {
                statement_id,
                lang_a,
                arity_a,
                lang_b,
                arity_b,
            } => write!(
                f,
                "{statement_id}: FormalArityDrift: {lang_a} arity {arity_a} != {lang_b} arity {arity_b}"
            ),
            Self::ArityDrift {
                statement_id,
                krate,
                item,
                formal_lang,
                formal_arity,
                rust_non_self_params,
                rust_total_params,
            } => write!(
                f,
                "{statement_id}: ArityDrift: '{krate}::{item}' rust params (non_self={rust_non_self_params}, total={rust_total_params}) != {formal_lang} formal arity {formal_arity}"
            ),
            Self::KindMismatch {
                statement_id,
                krate,
                item,
                expected,
                found,
            } => write!(
                f,
                "{statement_id}: KindMismatch: '{krate}::{item}' expected {expected}, found {found}"
            ),
            Self::TraitMethodDrift {
                statement_id,
                krate,
                item,
                missing_methods,
            } => write!(
                f,
                "{statement_id}: TraitMethodDrift: '{krate}::{item}' missing trait methods [{}]",
                missing_methods.join(", ")
            ),
            Self::NoFormalSpec {
                statement_id,
                krate,
                item,
            } => write!(
                f,
                "{statement_id}: NoFormalSpec: '{krate}::{item}' has zero parsed formal declarations"
            ),
        }
    }
}

/// Summary report produced by `formal-parity bind-check`.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct BindCheckReport {
    /// Number of `formal_parity.json` manifests checked.
    pub manifests_checked: usize,
    /// Total formal parity statements scanned.
    pub statements_checked: usize,
    /// Number of `consumer: {crate, item}` bindings verified.
    pub bindings_checked: usize,
    /// Number of 4-language formal declarations parsed and checked.
    pub formal_specs_checked: usize,
    /// All fail-closed faults detected (empty means clean).
    pub faults: Vec<BindCheckFault>,
}

impl BindCheckReport {
    /// Render the report as a canonical JSON object.
    #[must_use]
    pub fn to_json(&self) -> Json {
        let faults_json = self
            .faults
            .iter()
            .map(|f| Json::str(&f.to_string()))
            .collect();
        Json::obj([
            ("schema", Json::str(BIND_CHECK_SCHEMA)),
            ("ok", Json::Bool(self.faults.is_empty())),
            ("manifests_checked", Json::Int(self.manifests_checked as i64)),
            ("statements_checked", Json::Int(self.statements_checked as i64)),
            ("bindings_checked", Json::Int(self.bindings_checked as i64)),
            ("formal_specs_checked", Json::Int(self.formal_specs_checked as i64)),
            ("fault_count", Json::Int(self.faults.len() as i64)),
            ("faults", Json::Arr(faults_json)),
        ])
    }
}

/// Strip Rust `//` line comments, `/* ... */` block comments, string literals, raw strings
/// (`r#"..."#`), and char literals (`'"'`, `'\\'`) while preserving newlines and lifetimes (`'a`).
fn strip_rust_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    let mut block_depth: usize = 0;
    let mut in_str = false;
    while i < bytes.len() {
        if block_depth > 0 {
            if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
                block_depth += 1;
                i += 2;
            } else if i + 1 < bytes.len() && bytes[i] == b'*' && bytes[i + 1] == b'/' {
                block_depth -= 1;
                i += 2;
            } else {
                if bytes[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
            continue;
        }
        if in_str {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                out.push(' ');
                i += 2;
                continue;
            }
            if bytes[i] == b'"' {
                in_str = false;
            }
            if bytes[i] == b'\n' {
                out.push('\n');
            } else {
                out.push(' ');
            }
            i += 1;
            continue;
        }
        // Raw strings: r"...", r#"..."#, br"...", br#"..."#
        let raw_r_pos = if bytes[i] == b'r'
            && (i == 0 || !is_ident_char(bytes[i - 1]))
        {
            Some(i)
        } else if bytes[i] == b'b'
            && i + 1 < bytes.len()
            && bytes[i + 1] == b'r'
            && (i == 0 || !is_ident_char(bytes[i - 1]))
        {
            Some(i + 1)
        } else {
            None
        };
        if let Some(r_idx) = raw_r_pos {
            let mut j = r_idx + 1;
            let mut hashes = 0usize;
            while j < bytes.len() && bytes[j] == b'#' {
                hashes += 1;
                j += 1;
            }
            if j < bytes.len() && bytes[j] == b'"' {
                j += 1;
                out.push(' ');
                while j < bytes.len() {
                    if bytes[j] == b'"' {
                        let mut k = j + 1;
                        let mut matched = 0usize;
                        while matched < hashes && k < bytes.len() && bytes[k] == b'#' {
                            matched += 1;
                            k += 1;
                        }
                        if matched == hashes {
                            j = k;
                            break;
                        }
                    }
                    if bytes[j] == b'\n' {
                        out.push('\n');
                    }
                    j += 1;
                }
                i = j;
                continue;
            }
        }
        // Char literals: 'x', '\n', '\"', '\'' (must NOT swallow lifetimes like `'a`)
        if bytes[i] == b'\'' {
            if i + 2 < bytes.len() && bytes[i + 1] != b'\\' && bytes[i + 1] != b'\'' && bytes[i + 2] == b'\'' {
                out.push(' ');
                i += 3;
                continue;
            }
            if i + 3 < bytes.len() && bytes[i + 1] == b'\\' && bytes[i + 3] == b'\'' {
                out.push(' ');
                i += 4;
                continue;
            }
        }
        if bytes[i] == b'"' {
            in_str = true;
            out.push(' ');
            i += 1;
            continue;
        }
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            block_depth = 1;
            i += 2;
            continue;
        }
        if let Some(ch) = src[i..].chars().next() {
            out.push(ch);
            i += ch.len_utf8();
        } else {
            break;
        }
    }
    out
}

fn is_ident_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// Find the byte index of a keyword-preceded identifier (e.g. `fn foo`, `trait Bar`, `struct Baz`).
fn find_decl_after_keyword(src: &str, keyword: &str, name: &str) -> Option<usize> {
    let bytes = src.as_bytes();
    let kw_bytes = keyword.as_bytes();
    let name_bytes = name.as_bytes();
    let mut pos = 0;
    while pos + kw_bytes.len() < bytes.len() {
        let rel = src[pos..].find(keyword)?;
        let kw_start = pos + rel;
        let before_ok = kw_start == 0 || !is_ident_char(bytes[kw_start - 1]);
        let kw_end = kw_start + kw_bytes.len();
        let after_ok = kw_end < bytes.len() && bytes[kw_end].is_ascii_whitespace();
        if before_ok && after_ok {
            let mut cursor = kw_end;
            while cursor < bytes.len() && bytes[cursor].is_ascii_whitespace() {
                cursor += 1;
            }
            if bytes[cursor..].starts_with(name_bytes) {
                let name_end = cursor + name_bytes.len();
                let end_ok = name_end >= bytes.len() || !is_ident_char(bytes[name_end]);
                if end_ok {
                    return Some(name_end);
                }
            }
        }
        pos = kw_start + kw_bytes.len();
    }
    None
}

/// Skip balanced `<...>` generic parameters starting at `idx` if present.
fn skip_generics(src: &str, mut idx: usize) -> usize {
    let bytes = src.as_bytes();
    while idx < bytes.len() && bytes[idx].is_ascii_whitespace() {
        idx += 1;
    }
    if idx < bytes.len() && bytes[idx] == b'<' {
        let mut depth: usize = 0;
        while idx < bytes.len() {
            match bytes[idx] {
                b'<' => depth += 1,
                b'>' => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        return idx + 1;
                    }
                }
                _ => {}
            }
            idx += 1;
        }
    }
    idx
}

/// Extract balanced delimiter slice `( ... )` or `{ ... }` starting at `open_idx`.
fn extract_balanced(src: &str, open_idx: usize, open: u8, close: u8) -> Option<(&str, usize)> {
    let bytes = src.as_bytes();
    if open_idx >= bytes.len() || bytes[open_idx] != open {
        return None;
    }
    let mut depth: usize = 0;
    let mut i = open_idx;
    while i < bytes.len() {
        if bytes[i] == open {
            depth += 1;
        } else if bytes[i] == close {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                return Some((&src[open_idx + 1..i], i + 1));
            }
        }
        i += 1;
    }
    None
}

/// Split a parameter list at top-level commas (respecting `()`, `<>`, `[]`, `{}`).
fn split_top_level_commas(params: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let bytes = params.as_bytes();
    let mut paren: usize = 0;
    let mut angle: usize = 0;
    let mut bracket: usize = 0;
    let mut brace: usize = 0;
    let mut start = 0;
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'<' => angle += 1,
            b'>' => {
                if !(i > 0 && bytes[i - 1] == b'-') {
                    angle = angle.saturating_sub(1);
                }
            }
            b'[' => bracket += 1,
            b']' => bracket = bracket.saturating_sub(1),
            b'{' => brace += 1,
            b'}' => brace = brace.saturating_sub(1),
            b',' if paren == 0 && angle == 0 && bracket == 0 && brace == 0 => {
                let seg = params[start..i].trim();
                if !seg.is_empty() {
                    out.push(seg);
                }
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    let tail = params[start..].trim();
    if !tail.is_empty() {
        out.push(tail);
    }
    out
}

fn is_self_param(param: &str) -> bool {
    let trimmed = param.trim();
    if trimmed == "self" || trimmed == "mut self" {
        return true;
    }
    if let Some(rest) = trimmed.strip_prefix('&') {
        let rest = rest.trim();
        if rest == "self" || rest == "mut self" {
            return true;
        }
        if rest.starts_with('\'') {
            // `&'a self` or `&'a mut self`
            if let Some((_, after_lt)) = rest.split_once(char::is_whitespace) {
                let after_lt = after_lt.trim();
                return after_lt == "self" || after_lt == "mut self";
            }
        }
    }
    if let Some((lhs, _)) = trimmed.split_once(':') {
        let lhs = lhs.trim();
        return lhs == "self" || lhs == "mut self";
    }
    false
}

/// Extract the signature of a Rust item (`fn`, `trait`, `struct`, `enum`, `type`, `const`, `static`)
/// from stripped Rust source text.
///
/// `item_path` may be a bare identifier (`preserves`) or a module/type path
/// (`provenance_preserve::preserves`, `ReplicaCoalgebra::admit`).
#[must_use]
pub fn extract_rust_item_signature(rust_source: &str, item_path: &str) -> Option<RustItemSignature> {
    let cleaned = strip_rust_comments(rust_source);
    let target_name = item_path.rsplit_once("::").map_or(item_path, |(_, n)| n).trim();
    if target_name.is_empty() {
        return None;
    }

    // 1. Check `fn <name>`
    if let Some(after_name) = find_decl_after_keyword(&cleaned, "fn", target_name) {
        let after_gen = skip_generics(&cleaned, after_name);
        let bytes = cleaned.as_bytes();
        let mut cursor = after_gen;
        while cursor < bytes.len() && bytes[cursor].is_ascii_whitespace() {
            cursor += 1;
        }
        if let Some((param_str, after_params)) = extract_balanced(&cleaned, cursor, b'(', b')') {
            let params = split_top_level_commas(param_str);
            let has_self = params.first().is_some_and(|p| is_self_param(p));
            let total_params = params.len();
            let non_self_params = if has_self {
                total_params.saturating_sub(1)
            } else {
                total_params
            };
            let rest = &cleaned[after_params..];
            let header_end = rest
                .find('{')
                .or_else(|| rest.find(';'))
                .map_or(rest.len(), |i| i);
            let ret_slice = rest[..header_end].trim();
            let (has_return_type, returns_witness) =
                if let Some(after_arrow) = ret_slice.strip_prefix("->") {
                    let ret_ty = after_arrow
                        .split("where")
                        .next()
                        .map_or("", str::trim);
                    let is_witness = ret_ty == "bool"
                        || ret_ty.starts_with("Result<")
                        || ret_ty.starts_with("std::result::Result<")
                        || ret_ty.starts_with("Option<");
                    (!ret_ty.is_empty() && ret_ty != "()", is_witness)
                } else {
                    (false, false)
                };
            return Some(RustItemSignature {
                name: target_name.to_string(),
                kind: RustItemKind::Fn {
                    non_self_params,
                    total_params,
                    has_self,
                    has_return_type,
                    returns_witness,
                },
            });
        }
    }

    // 2. Check `trait <name>`
    if let Some(after_name) = find_decl_after_keyword(&cleaned, "trait", target_name) {
        if let Some(brace_rel) = cleaned[after_name..].find('{') {
            let brace_idx = after_name + brace_rel;
            if let Some((body, _)) = extract_balanced(&cleaned, brace_idx, b'{', b'}') {
                let methods = extract_trait_methods(body);
                return Some(RustItemSignature {
                    name: target_name.to_string(),
                    kind: RustItemKind::Trait { methods },
                });
            }
        }
    }

    // 3. Check `struct`, `enum`, `type`, `mod`
    for kw in ["struct", "enum", "type", "mod"] {
        if find_decl_after_keyword(&cleaned, kw, target_name).is_some() {
            return Some(RustItemSignature {
                name: target_name.to_string(),
                kind: RustItemKind::Type,
            });
        }
    }

    // 4. Check `const`, `static`
    for kw in ["const", "static"] {
        if find_decl_after_keyword(&cleaned, kw, target_name).is_some() {
            return Some(RustItemSignature {
                name: target_name.to_string(),
                kind: RustItemKind::Const,
            });
        }
    }

    None
}

fn extract_trait_methods(body: &str) -> BTreeSet<String> {
    let mut methods = BTreeSet::new();
    let bytes = body.as_bytes();
    let mut pos = 0;
    while pos + 2 < bytes.len() {
        let Some(rel) = body[pos..].find("fn") else {
            break;
        };
        let kw_start = pos + rel;
        let before_ok = kw_start == 0 || !is_ident_char(bytes[kw_start - 1]);
        let kw_end = kw_start + 2;
        let after_ok = kw_end < bytes.len() && bytes[kw_end].is_ascii_whitespace();
        if before_ok && after_ok {
            let mut cursor = kw_end;
            while cursor < bytes.len() && bytes[cursor].is_ascii_whitespace() {
                cursor += 1;
            }
            let ident_start = cursor;
            while cursor < bytes.len() && is_ident_char(bytes[cursor]) {
                cursor += 1;
            }
            if cursor > ident_start {
                methods.insert(body[ident_start..cursor].to_string());
            }
        }
        pos = kw_start + 2;
    }
    methods
}

/// Count top-level function arrows (`->` or `→`) in a type signature string,
/// ignoring arrows nested inside parentheses, braces, or brackets and skipping
/// Haskell constraint prefixes (`... =>`).
fn count_top_level_arrows(sig: &str) -> usize {
    let work = match sig.find("=>") {
        Some(idx) => &sig[idx + 2..],
        None => sig,
    };
    let chars: Vec<char> = work.chars().collect();
    let mut paren: usize = 0;
    let mut brace: usize = 0;
    let mut bracket: usize = 0;
    let mut arrows: usize = 0;
    let mut i = 0;
    while i < chars.len() {
        match chars[i] {
            '(' => paren += 1,
            ')' => paren = paren.saturating_sub(1),
            '{' => brace += 1,
            '}' => brace = brace.saturating_sub(1),
            '[' => bracket += 1,
            ']' => bracket = bracket.saturating_sub(1),
            '→' if paren == 0 && brace == 0 && bracket == 0 => {
                arrows += 1;
            }
            '-' if paren == 0
                && brace == 0
                && bracket == 0
                && i + 1 < chars.len()
                && chars[i + 1] == '>' =>
            {
                arrows += 1;
                i += 1;
            }
            _ => {}
        }
        i += 1;
    }
    arrows
}

/// Count explicit binder groups `(x y : T)` in Lean/Coq headers (skipping `{...}` and `[...]`).
fn count_explicit_binders(header: &str) -> usize {
    let chars: Vec<char> = header.chars().collect();
    let mut count = 0;
    let mut i = 0;
    while i < chars.len() {
        match chars[i] {
            '{' => {
                let mut depth = 1usize;
                i += 1;
                while i < chars.len() && depth > 0 {
                    if chars[i] == '{' {
                        depth += 1;
                    } else if chars[i] == '}' {
                        depth -= 1;
                    }
                    i += 1;
                }
            }
            '[' => {
                let mut depth = 1usize;
                i += 1;
                while i < chars.len() && depth > 0 {
                    if chars[i] == '[' {
                        depth += 1;
                    } else if chars[i] == ']' {
                        depth -= 1;
                    }
                    i += 1;
                }
            }
            '(' => {
                let start = i + 1;
                let mut depth = 1usize;
                i += 1;
                while i < chars.len() && depth > 0 {
                    if chars[i] == '(' {
                        depth += 1;
                    } else if chars[i] == ')' {
                        depth -= 1;
                    }
                    i += 1;
                }
                let end = i.saturating_sub(1);
                if start < end {
                    let inner: String = chars[start..end].iter().collect();
                    if let Some((names_part, _)) = inner.split_once(':') {
                        let n = names_part
                            .split_whitespace()
                            .filter(|tok| !tok.is_empty())
                            .count();
                        count += if n == 0 { 1 } else { n };
                    } else {
                        count += 1;
                    }
                }
            }
            ':' => break,
            _ => {
                i += 1;
            }
        }
    }
    count
}

fn is_unit_return(ret: &str) -> bool {
    let t = ret.trim();
    t == "()" || t == "Unit" || t == "unit" || t == "⊤"
}

fn last_arrow_segment(sig: &str) -> &str {
    let mut best = sig;
    if let Some((_, rhs)) = best.rsplit_once('→') {
        best = rhs;
    }
    if let Some((_, rhs)) = best.rsplit_once("->") {
        best = rhs;
    }
    best.trim()
}

/// Extract a declaration's kind and explicit parameter arity from Lean, Coq, Agda, or Haskell source.
#[must_use]
pub fn extract_formal_decl_signature(
    lang: &str,
    source: &str,
    decl_name: &str,
) -> Option<FormalDeclSig> {
    let short_name = decl_name.rsplit_once('.').map_or(decl_name, |(_, n)| n).trim();
    if short_name.is_empty() {
        return None;
    }
    match lang {
        "lean" => extract_lean_sig(source, short_name, decl_name),
        "coq" => extract_coq_sig(source, short_name, decl_name),
        "agda" => extract_agda_sig(source, short_name, decl_name),
        "haskell" => extract_haskell_sig(source, short_name, decl_name),
        _ => None,
    }
}

fn matches_lean_name(rest: &str, full_name: &str) -> Option<usize> {
    let mut candidate = full_name;
    loop {
        if strip_ident(rest, candidate).is_some() {
            return Some(candidate.len());
        }
        match candidate.split_once('.') {
            Some((_, tail)) if !tail.is_empty() => candidate = tail,
            _ => return None,
        }
    }
}

fn extract_lean_sig(source: &str, _short_name: &str, full_name: &str) -> Option<FormalDeclSig> {
    let lines: Vec<&str> = source.lines().collect();
    for (idx, line) in lines.iter().enumerate() {
        let trimmed = line.trim();
        if trimmed.starts_with("--") {
            continue;
        }
        let body = trimmed
            .strip_prefix("private ")
            .or_else(|| trimmed.strip_prefix("protected "))
            .or_else(|| trimmed.strip_prefix("local "))
            .or_else(|| trimmed.strip_prefix("scoped "))
            .or_else(|| trimmed.strip_prefix("noncomputable "))
            .map_or(trimmed, str::trim);
        for kw in ["theorem ", "lemma ", "axiom ", "instance "] {
            if let Some(rest) = body.strip_prefix(kw) {
                if matches_lean_name(rest, full_name).is_some() {
                    return Some(FormalDeclSig {
                        lang: "lean".to_string(),
                        name: full_name.to_string(),
                        kind: FormalDeclKind::PropOrTheorem,
                    });
                }
            }
        }
        for kw in ["structure ", "inductive ", "abbrev "] {
            if let Some(rest) = body.strip_prefix(kw) {
                if matches_lean_name(rest, full_name).is_some() {
                    return Some(FormalDeclSig {
                        lang: "lean".to_string(),
                        name: full_name.to_string(),
                        kind: FormalDeclKind::RecordOrType,
                    });
                }
            }
        }
        if let Some(rest) = body.strip_prefix("class ") {
            if matches_lean_name(rest, full_name).is_some() {
                return Some(FormalDeclSig {
                    lang: "lean".to_string(),
                    name: full_name.to_string(),
                    kind: FormalDeclKind::TraitOrClass {
                        methods: BTreeSet::new(),
                    },
                });
            }
        }
        if let Some(rest) = body.strip_prefix("def ") {
            if let Some(matched_len) = matches_lean_name(rest, full_name) {
                let after = &rest[matched_len..];
                // Accumulate multi-line header up to `:=` or `where`.
                let mut header = after.to_string();
                let mut j = idx + 1;
                while !header.contains(":=") && !header.contains(" where") && j < lines.len() {
                    let next = lines[j].trim();
                    if next.is_empty()
                        || next.starts_with("def ")
                        || next.starts_with("theorem ")
                        || next.starts_with("lemma ")
                        || next.starts_with("structure ")
                        || next.starts_with("inductive ")
                    {
                        break;
                    }
                    header.push(' ');
                    header.push_str(next);
                    j += 1;
                }
                let before_assign = header.split(":=").next().map_or(header.as_str(), str::trim);
                let binders = count_explicit_binders(before_assign);
                let (arrow_arity, ret_str) = match split_header_type(before_assign) {
                    Some(ty) => (count_top_level_arrows(ty), last_arrow_segment(ty)),
                    None => (0, ""),
                };
                if ret_str == "Prop" || ret_str.starts_with("Prop ") {
                    return Some(FormalDeclSig {
                        lang: "lean".to_string(),
                        name: full_name.to_string(),
                        kind: FormalDeclKind::PropOrTheorem,
                    });
                }
                return Some(FormalDeclSig {
                    lang: "lean".to_string(),
                    name: full_name.to_string(),
                    kind: FormalDeclKind::Function {
                        arity: binders + arrow_arity,
                        returns_unit: is_unit_return(ret_str),
                    },
                });
            }
        }
    }
    None
}

fn extract_coq_sig(source: &str, short_name: &str, full_name: &str) -> Option<FormalDeclSig> {
    for line in source.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("(*") {
            continue;
        }
        for kw in ["Theorem ", "Lemma ", "Proposition ", "Corollary ", "Axiom "] {
            if let Some(rest) = trimmed.strip_prefix(kw) {
                if starts_with_ident(rest, short_name) {
                    return Some(FormalDeclSig {
                        lang: "coq".to_string(),
                        name: full_name.to_string(),
                        kind: FormalDeclKind::PropOrTheorem,
                    });
                }
            }
        }
        for kw in ["Record ", "Inductive ", "Variant "] {
            if let Some(rest) = trimmed.strip_prefix(kw) {
                if starts_with_ident(rest, short_name) {
                    return Some(FormalDeclSig {
                        lang: "coq".to_string(),
                        name: full_name.to_string(),
                        kind: FormalDeclKind::RecordOrType,
                    });
                }
            }
        }
        if let Some(rest) = trimmed.strip_prefix("Class ") {
            if starts_with_ident(rest, short_name) {
                return Some(FormalDeclSig {
                    lang: "coq".to_string(),
                    name: full_name.to_string(),
                    kind: FormalDeclKind::TraitOrClass {
                        methods: BTreeSet::new(),
                    },
                });
            }
        }
        for kw in ["Definition ", "Fixpoint "] {
            if let Some(rest) = trimmed.strip_prefix(kw) {
                if let Some(after) = strip_ident(rest, short_name) {
                    let before_assign = after.split(":=").next().map_or(after, str::trim);
                    let binders = count_explicit_binders(before_assign);
                    let (arrow_arity, ret_str) = match split_header_type(before_assign) {
                        Some(ty) => (count_top_level_arrows(ty), last_arrow_segment(ty)),
                        None => (0, ""),
                    };
                    if ret_str == "Prop" {
                        return Some(FormalDeclSig {
                            lang: "coq".to_string(),
                            name: full_name.to_string(),
                            kind: FormalDeclKind::PropOrTheorem,
                        });
                    }
                    return Some(FormalDeclSig {
                        lang: "coq".to_string(),
                        name: full_name.to_string(),
                        kind: FormalDeclKind::Function {
                            arity: binders + arrow_arity,
                            returns_unit: is_unit_return(ret_str),
                        },
                    });
                }
            }
        }
    }
    None
}

fn extract_agda_sig(source: &str, short_name: &str, full_name: &str) -> Option<FormalDeclSig> {
    for line in source.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("--") {
            continue;
        }
        for kw in ["record ", "data "] {
            if let Some(rest) = trimmed.strip_prefix(kw) {
                if starts_with_ident(rest, short_name) {
                    return Some(FormalDeclSig {
                        lang: "agda".to_string(),
                        name: full_name.to_string(),
                        kind: FormalDeclKind::RecordOrType,
                    });
                }
            }
        }
        if let Some(after) = strip_ident(trimmed, short_name) {
            let after = after.trim_start();
            if let Some(ty) = after.strip_prefix(':') {
                let ty = ty.trim();
                if ty.starts_with("Set") {
                    return Some(FormalDeclSig {
                        lang: "agda".to_string(),
                        name: full_name.to_string(),
                        kind: FormalDeclKind::RecordOrType,
                    });
                }
                let arity = count_top_level_arrows(ty);
                let ret_str = last_arrow_segment(ty);
                if ret_str.contains('≡') || ret_str == "Set" {
                    return Some(FormalDeclSig {
                        lang: "agda".to_string(),
                        name: full_name.to_string(),
                        kind: FormalDeclKind::PropOrTheorem,
                    });
                }
                return Some(FormalDeclSig {
                    lang: "agda".to_string(),
                    name: full_name.to_string(),
                    kind: FormalDeclKind::Function {
                        arity,
                        returns_unit: is_unit_return(ret_str),
                    },
                });
            }
        }
    }
    None
}

fn extract_haskell_sig(source: &str, short_name: &str, full_name: &str) -> Option<FormalDeclSig> {
    for line in source.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("--") {
            continue;
        }
        // LiquidHaskell refinement/reflect/measure signature: `{-@ [reflect|measure|inline|assume] name ... @-}`
        if let Some(lh_rest) = trimmed.strip_prefix("{-@") {
            let lh_body = lh_rest.trim_start();
            let lh_name = lh_body
                .strip_prefix("reflect ")
                .or_else(|| lh_body.strip_prefix("measure "))
                .or_else(|| lh_body.strip_prefix("inline "))
                .or_else(|| lh_body.strip_prefix("assume "))
                .map_or(lh_body, str::trim_start);
            if starts_with_ident(lh_name, short_name) {
                return Some(FormalDeclSig {
                    lang: "haskell".to_string(),
                    name: full_name.to_string(),
                    kind: FormalDeclKind::PropOrTheorem,
                });
            }
            continue;
        }
        if trimmed.starts_with("{-") {
            continue;
        }
        for kw in ["data ", "newtype ", "type "] {
            if let Some(rest) = trimmed.strip_prefix(kw) {
                if starts_with_ident(rest, short_name) {
                    return Some(FormalDeclSig {
                        lang: "haskell".to_string(),
                        name: full_name.to_string(),
                        kind: FormalDeclKind::RecordOrType,
                    });
                }
            }
        }
        if let Some(rest) = trimmed.strip_prefix("class ") {
            // Handle optional `class (Eq a) => Name a where`
            let after_ctx = match rest.find("=>") {
                Some(idx) => rest[idx + 2..].trim(),
                None => rest.trim(),
            };
            if starts_with_ident(after_ctx, short_name) {
                return Some(FormalDeclSig {
                    lang: "haskell".to_string(),
                    name: full_name.to_string(),
                    kind: FormalDeclKind::TraitOrClass {
                        methods: BTreeSet::new(),
                    },
                });
            }
        }
        if let Some(after) = strip_ident(trimmed, short_name) {
            let after = after.trim_start();
            if let Some(ty) = after.strip_prefix("::") {
                let ty = ty.trim();
                let arity = count_top_level_arrows(ty);
                let ret_str = last_arrow_segment(ty);
                return Some(FormalDeclSig {
                    lang: "haskell".to_string(),
                    name: full_name.to_string(),
                    kind: FormalDeclKind::Function {
                        arity,
                        returns_unit: is_unit_return(ret_str),
                    },
                });
            }
        }
    }
    None
}

fn starts_with_ident(text: &str, ident: &str) -> bool {
    strip_ident(text, ident).is_some()
}

fn strip_ident<'a>(text: &'a str, ident: &str) -> Option<&'a str> {
    let rest = text.strip_prefix(ident)?;
    match rest.as_bytes().first() {
        None => Some(rest),
        Some(&b) if !is_ident_char(b) && b != b'\'' => Some(rest),
        _ => None,
    }
}

/// Find the top-level `:` separating binders from the return type in Lean/Coq headers.
fn split_header_type(header: &str) -> Option<&str> {
    let bytes = header.as_bytes();
    let mut paren: usize = 0;
    let mut brace: usize = 0;
    let mut bracket: usize = 0;
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'{' => brace += 1,
            b'}' => brace = brace.saturating_sub(1),
            b'[' => bracket += 1,
            b']' => bracket = bracket.saturating_sub(1),
            b':' if paren == 0 && brace == 0 && bracket == 0 => {
                if i + 1 < bytes.len() && bytes[i + 1] == b'=' {
                    return None;
                }
                return Some(header[i + 1..].trim());
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// Pure fail-closed check of one statement's runtime Rust binding against its 4-language formal
/// declarations and optional explicit trait-method contract.
#[must_use]
pub fn check_statement_binding(
    statement_id: &str,
    krate: &str,
    item: &str,
    rust_sig: Option<&RustItemSignature>,
    formal_sigs: &[FormalDeclSig],
    expected_trait_methods: &BTreeSet<String>,
) -> Vec<BindCheckFault> {
    let mut faults = Vec::new();

    // 1. Check 4-language formal function arity consistency ONLY for executable Function specs
    // (never for PropOrTheorem or RecordOrType declarations, where LiquidHaskell proofs legitimately
    // carry extra proof arguments).
    let has_non_fn_formal = formal_sigs
        .iter()
        .any(|sig| !matches!(sig.kind, FormalDeclKind::Function { .. }));
    let fn_specs: Vec<(&str, usize)> = if has_non_fn_formal {
        Vec::new()
    } else {
        formal_sigs
            .iter()
            .filter_map(|sig| match sig.kind {
                FormalDeclKind::Function { arity, .. } => Some((sig.lang.as_str(), arity)),
                _ => None,
            })
            .collect()
    };
    if let Some(&(first_lang, first_arity)) = fn_specs.first() {
        for &(other_lang, other_arity) in fn_specs.iter().skip(1) {
            if other_arity != first_arity {
                faults.push(BindCheckFault::FormalArityDrift {
                    statement_id: statement_id.to_string(),
                    lang_a: first_lang.to_string(),
                    arity_a: first_arity,
                    lang_b: other_lang.to_string(),
                    arity_b: other_arity,
                });
            }
        }
    }

    // 2. Rust item must exist.
    let Some(rust) = rust_sig else {
        faults.push(BindCheckFault::MissingRustItem {
            statement_id: statement_id.to_string(),
            krate: krate.to_string(),
            item: item.to_string(),
        });
        return faults;
    };

    // 3. Compare Rust signature against formal executable Function arity (if both are functions
    // and the Rust consumer is not a 0-arg witness predicate returning bool/Result).
    match &rust.kind {
        RustItemKind::Fn {
            non_self_params,
            total_params,
            returns_witness,
            ..
        } => {
            if !expected_trait_methods.is_empty() {
                faults.push(BindCheckFault::KindMismatch {
                    statement_id: statement_id.to_string(),
                    krate: krate.to_string(),
                    item: item.to_string(),
                    expected: "trait".to_string(),
                    found: "fn".to_string(),
                });
            }
            let is_zero_arg_witness = *non_self_params == 0 && *returns_witness;
            if !is_zero_arg_witness {
                if let Some(&(formal_lang, formal_arity)) = fn_specs.first() {
                    // Functional formal specs pass the receiver explicitly, so a Rust method's
                    // `total_params` (including `self`) is the exact arity convention.
                    if *total_params != formal_arity {
                        faults.push(BindCheckFault::ArityDrift {
                            statement_id: statement_id.to_string(),
                            krate: krate.to_string(),
                            item: item.to_string(),
                            formal_lang: formal_lang.to_string(),
                            formal_arity,
                            rust_non_self_params: *non_self_params,
                            rust_total_params: *total_params,
                        });
                    }
                }
            }
        }
        RustItemKind::Trait { methods } => {
            let mut required: BTreeSet<String> = expected_trait_methods.clone();
            for sig in formal_sigs {
                if let FormalDeclKind::TraitOrClass {
                    methods: formal_methods,
                } = &sig.kind
                {
                    required.extend(formal_methods.iter().cloned());
                }
            }
            let missing: Vec<String> = required.difference(methods).cloned().collect();
            if !missing.is_empty() {
                faults.push(BindCheckFault::TraitMethodDrift {
                    statement_id: statement_id.to_string(),
                    krate: krate.to_string(),
                    item: item.to_string(),
                    missing_methods: missing,
                });
            }
        }
        RustItemKind::Type | RustItemKind::Const => {
            if !expected_trait_methods.is_empty() {
                faults.push(BindCheckFault::KindMismatch {
                    statement_id: statement_id.to_string(),
                    krate: krate.to_string(),
                    item: item.to_string(),
                    expected: "trait".to_string(),
                    found: match rust.kind {
                        RustItemKind::Type => "type".to_string(),
                        RustItemKind::Const => "const".to_string(),
                        _ => "other".to_string(),
                    },
                });
            }
        }
    }

    faults
}

/// Strip trailing `#[cfg(test)]` module blocks so test-only helpers never satisfy production
/// runtime bindings.
fn strip_cfg_test_section(src: &str) -> &str {
    match src.find("#[cfg(test)]") {
        Some(idx) => &src[..idx],
        None => src,
    }
}

/// Locate a Rust item signature across a crate's production source files (excluding `#[cfg(test)]`),
/// scoping strictly to the named module file when `item_path` has a `module::item` prefix that
/// corresponds to a module file in the crate.
fn find_rust_item_in_files(
    files: &[(PathBuf, String)],
    item_path: &str,
) -> Option<RustItemSignature> {
    let module_hint = item_path.split("::").next().filter(|_| item_path.contains("::"));
    if let Some(hint) = module_hint {
        let matching_mod_files: Vec<&(PathBuf, String)> = files
            .iter()
            .filter(|(path, _)| {
                let stem_ok = path
                    .file_stem()
                    .and_then(|s| s.to_str())
                    .is_some_and(|s| s == hint);
                let dir_ok = path
                    .parent()
                    .and_then(|p| p.file_name())
                    .and_then(|s| s.to_str())
                    .is_some_and(|s| s == hint);
                stem_ok || dir_ok
            })
            .collect();
        if !matching_mod_files.is_empty() {
            for (_, src) in &matching_mod_files {
                if let Some(sig) =
                    extract_rust_item_signature(strip_cfg_test_section(src), item_path)
                {
                    return Some(sig);
                }
            }
            // Check parent type inside the matching module for `mod::Enum::Variant`.
            if let Some((parent_path, _)) = item_path.rsplit_once("::") {
                let parent_name = parent_path
                    .rsplit_once("::")
                    .map_or(parent_path, |(_, n)| n);
                if parent_name.chars().next().is_some_and(char::is_uppercase) {
                    for (_, src) in &matching_mod_files {
                        if let Some(sig) =
                            extract_rust_item_signature(strip_cfg_test_section(src), parent_path)
                        {
                            return Some(sig);
                        }
                    }
                }
            }
            return None;
        }
    }
    for (_, src) in files {
        if let Some(sig) = extract_rust_item_signature(strip_cfg_test_section(src), item_path) {
            return Some(sig);
        }
    }
    if let Some((parent_path, _leaf)) = item_path.rsplit_once("::") {
        let parent_name = parent_path
            .rsplit_once("::")
            .map_or(parent_path, |(_, n)| n);
        if parent_name
            .chars()
            .next()
            .is_some_and(char::is_uppercase)
        {
            for (_, src) in files {
                if let Some(sig) =
                    extract_rust_item_signature(strip_cfg_test_section(src), parent_path)
                {
                    return Some(sig);
                }
            }
        }
    }
    None
}

/// Recursively collect all `.rs` files under `dir`.
fn collect_rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    paths.sort();
    for path in paths {
        if path.is_dir() {
            collect_rs_files(&path, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("rs") {
            out.push(path);
        }
    }
}

/// Locate a crate's `src/` directory under `workspace/umst/` (supports top-level crates,
/// `umst-foundations/crates/<krate>`, `umst-manifold/<krate>`, `umst-ucrs/Rust`, and
/// `umst-formal/constants-rs`).
fn find_crate_src_dir(workspace: &Path, krate: &str) -> Option<PathBuf> {
    let direct = workspace.join("umst").join(krate).join("src");
    if direct.is_dir() {
        return Some(direct);
    }
    if krate == "umst-constants" {
        let p = workspace
            .join("umst")
            .join("umst-formal")
            .join("constants-rs")
            .join("src");
        if p.is_dir() {
            return Some(p);
        }
    }
    if krate == "umst-ucrs" {
        for p in [
            workspace.join("umst").join("umst-ucrs").join("Rust").join("src"),
            workspace.join("umst-ucrs").join("Rust").join("src"),
        ] {
            if p.is_dir() {
                return Some(p);
            }
        }
    }
    for sub in [
        "umst-foundations/crates",
        "umst-manifold",
        "umst-meta/crates",
        "umst-formal/tools",
    ] {
        let candidate = workspace.join("umst").join(sub).join(krate).join("src");
        if candidate.is_dir() {
            return Some(candidate);
        }
    }
    // Fallback: scan one level under `workspace/umst/*/` for a crate dir matching `krate`.
    if let Ok(entries) = std::fs::read_dir(workspace.join("umst")) {
        for entry in entries.flatten() {
            let p = entry.path().join(krate).join("src");
            if p.is_dir() {
                return Some(p);
            }
            let c = entry.path().join("crates").join(krate).join("src");
            if c.is_dir() {
                return Some(c);
            }
        }
    }
    let direct_ws = workspace.join(krate).join("src");
    if direct_ws.is_dir() {
        return Some(direct_ws);
    }
    None
}

/// Discover all `formal_parity.json` manifests under `workspace/umst/`.
fn discover_manifests(workspace: &Path) -> Vec<PathBuf> {
    let mut found = Vec::new();
    let root_manifest = workspace.join("formal_parity.json");
    if root_manifest.is_file() {
        found.push(root_manifest);
    }
    let umst_dir = workspace.join("umst");
    if let Ok(entries) = std::fs::read_dir(&umst_dir) {
        let mut dirs: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
        dirs.sort();
        for dir in dirs {
            let candidate = dir.join("formal_parity.json");
            if candidate.is_file() {
                found.push(candidate);
            }
        }
    }
    found
}

/// Run the `formal-parity bind-check` CLI subcommand.
///
/// # Errors
/// Returns [`CommandRefusal`] on invalid CLI flags, missing files, or malformed JSON.
pub fn run_bind_check(args: &[String], cwd: &Path) -> Result<CommandOutput, CommandRefusal> {
    let mut manifests: Vec<PathBuf> = Vec::new();
    let mut workspace: Option<PathBuf> = None;
    let mut json_out = false;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--manifest" => {
                let val = args.get(i + 1).ok_or_else(|| {
                    CommandRefusal::Usage("--manifest requires a path".to_string())
                })?;
                manifests.push(cwd.join(val));
                i += 2;
            }
            "--workspace" => {
                let val = args.get(i + 1).ok_or_else(|| {
                    CommandRefusal::Usage("--workspace requires a directory".to_string())
                })?;
                workspace = Some(cwd.join(val));
                i += 2;
            }
            "--json" => {
                json_out = true;
                i += 1;
            }
            other => {
                return Err(CommandRefusal::Usage(format!(
                    "bind-check: unexpected argument '{other}'"
                )));
            }
        }
    }

    let ws_root = match workspace {
        Some(w) => w,
        None => cwd.to_path_buf(),
    };
    if manifests.is_empty() {
        manifests = discover_manifests(&ws_root);
    }
    if manifests.is_empty() {
        return Err(CommandRefusal::Usage(format!(
            "bind-check: no formal_parity.json found under {}",
            ws_root.display()
        )));
    }

    let mut report = BindCheckReport::default();
    let mut crate_files: BTreeMap<String, Option<Vec<(PathBuf, String)>>> = BTreeMap::new();
    let mut formal_file_cache: BTreeMap<PathBuf, Result<String, String>> = BTreeMap::new();
    let empty_methods: BTreeSet<String> = BTreeSet::new();

    for manifest_path in &manifests {
        let raw = std::fs::read_to_string(manifest_path).map_err(|e| CommandRefusal::Io {
            path: manifest_path.display().to_string(),
            detail: e.to_string(),
        })?;
        let doc: Value = serde_json::from_str(&raw).map_err(|e| CommandRefusal::NotJson {
            path: manifest_path.display().to_string(),
            detail: e.to_string(),
        })?;
        let Some(statements) = doc.get("statements").and_then(Value::as_array) else {
            return Err(CommandRefusal::NotJson {
                path: manifest_path.display().to_string(),
                detail: "missing statements array".to_string(),
            });
        };
        let repo_root = manifest_path.parent().map_or(cwd, |p| p);
        report.manifests_checked += 1;

        for stmt in statements {
            report.statements_checked += 1;
            let stmt_id = stmt
                .get("id")
                .and_then(Value::as_str)
                .map_or("<unnamed>", |s| s);

            let Some(consumer_val) = stmt.get("consumer") else {
                continue;
            };
            let consumer = Consumer::parse(consumer_val).map_err(|detail| CommandRefusal::NotJson {
                path: manifest_path.display().to_string(),
                detail: format!("{stmt_id}: {detail}"),
            })?;
            let Consumer::Item { krate, item, .. } = consumer else {
                continue;
            };

            report.bindings_checked += 1;

            // Load and cache crate Rust source files individually (prevents cross-file contamination
            // and allows module-stem prioritization for `module::item` paths).
            let files_opt = crate_files
                .entry(krate.clone())
                .or_insert_with(|| {
                    let src_dir = find_crate_src_dir(&ws_root, &krate)?;
                    let mut paths = Vec::new();
                    collect_rs_files(&src_dir, &mut paths);
                    let mut loaded = Vec::with_capacity(paths.len());
                    for f in paths {
                        if let Ok(text) = std::fs::read_to_string(&f) {
                            loaded.push((f, text));
                        }
                    }
                    Some(loaded)
                });
            let Some(rs_files) = files_opt.as_deref() else {
                report.faults.push(BindCheckFault::MissingRustCrate {
                    statement_id: stmt_id.to_string(),
                    krate,
                });
                continue;
            };

            let rust_sig = find_rust_item_in_files(rs_files, &item);

            // Detect whether this parity row is a Proved/Property/Liquid theorem row.
            let is_theorem_row = LANGUAGES.iter().any(|lang| {
                stmt.get(*lang)
                    .and_then(|e| e.get("twin_kind"))
                    .and_then(Value::as_str)
                    .is_some_and(|tk| {
                        matches!(
                            tk,
                            "Proved" | "Property" | "LiquidChecked" | "LiquidUnchecked"
                        )
                    })
            });

            // Load and parse 4-language formal declarations.
            let mut formal_sigs = Vec::new();
            for lang in LANGUAGES {
                if let Ok(Entry::Named { name, file }) = entry_of(stmt, lang) {
                    let full_path = repo_root.join(&file);
                    let content = formal_file_cache
                        .entry(full_path.clone())
                        .or_insert_with(|| {
                            std::fs::read_to_string(&full_path).map_err(|e| e.to_string())
                        });
                    match content.as_deref() {
                        Ok(src) => {
                            if let Some(mut sig) = extract_formal_decl_signature(lang, src, &name) {
                                if is_theorem_row {
                                    sig.kind = FormalDeclKind::PropOrTheorem;
                                }
                                report.formal_specs_checked += 1;
                                formal_sigs.push(sig);
                            } else {
                                report.faults.push(BindCheckFault::MissingFormalDecl {
                                    statement_id: stmt_id.to_string(),
                                    lang: lang.to_string(),
                                    file,
                                    decl_name: name,
                                });
                            }
                        }
                        Err(_) => {
                            report.faults.push(BindCheckFault::MissingFormalDecl {
                                statement_id: stmt_id.to_string(),
                                lang: lang.to_string(),
                                file,
                                decl_name: name,
                            });
                        }
                    }
                }
            }

            if formal_sigs.is_empty() && !report.faults.iter().any(|f| matches!(f, BindCheckFault::MissingFormalDecl { statement_id, .. } if statement_id == stmt_id)) {
                report.faults.push(BindCheckFault::NoFormalSpec {
                    statement_id: stmt_id.to_string(),
                    krate: krate.clone(),
                    item: item.clone(),
                });
            }

            let stmt_faults = check_statement_binding(
                stmt_id,
                &krate,
                &item,
                rust_sig.as_ref(),
                &formal_sigs,
                &empty_methods,
            );
            report.faults.extend(stmt_faults);
        }
    }

    if report.bindings_checked == 0 {
        return Err(CommandRefusal::Usage(
            "bind-check: 0 consumer bindings checked across manifests".to_string(),
        ));
    }

    let stdout = if json_out {
        let rendered = report
            .to_json()
            .render(2)
            .map_err(|e| CommandRefusal::Usage(e.to_string()))?;
        format!("{rendered}\n")
    } else {
        let mut s = String::new();
        let _ = writeln!(
            &mut s,
            "bind-check: manifests={} statements={} bindings={} formal_specs={} faults={}",
            report.manifests_checked,
            report.statements_checked,
            report.bindings_checked,
            report.formal_specs_checked,
            report.faults.len()
        );
        for fault in &report.faults {
            let _ = writeln!(&mut s, "  FAULT {fault}");
        }
        s
    };

    if report.faults.is_empty() {
        Ok(CommandOutput::ok(stdout))
    } else {
        Ok(CommandOutput {
            code: 1,
            stdout,
            stderr: String::new(),
        })
    }
}
