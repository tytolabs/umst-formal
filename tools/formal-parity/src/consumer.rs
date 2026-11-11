// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! Each parity row names its consumer and the kind of each twin.
//!
//! A row's `consumer` is `{crate, item}` (with `key` when the item is a law table and the row is one of its entries)
//! or `{absent: {cell}}`, a typed Absent naming the cell that will wire it. The rows of the base commit that have no
//! consumer are listed in the repository's `unwired_debt.json`, which may only shrink. Each language entry carries a
//! `twin_kind` computed from its source ([`crate::coverage::twin_kind_in`], a LiquidHaskell twin read against the
//! repository's liquid ledger), and the rows whose twins do not carry the
//! Lean statement are listed in `twin_debt.json`, which may only shrink. A row a law table pins names that table's
//! entry, and a consumer naming a table names one of its entries: checked both ways.
//!
//! Composition. Types: [`Consumer`] is a sum, a twin kind is [`TwinKind`], and each way a row falls short is a variant
//! of [`RowFault`]; an absent debt list is `None`, never an empty default. Category: [`row_faults`] is a total function
//! of the document, the debt lists, the law tables and the twin sources; faults of disjoint rows concatenate. Graph:
//! no crate edge; a law table is read as text at the command edge. Exact arithmetic: counts only. Lambda: pure; the
//! [`ojson`] editor rewrites the document keeping its key order and layout.

use crate::coverage::{lean_declarations, liquid_ledger, twin_kind_in, DeclKind, LiquidLedger, TwinKind, TWIN_LANGUAGES};
use crate::{declared, entry_of, Entry, LANGUAGES};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

/// The file name of a repository's unwired-row list.
pub const UNWIRED_FILE: &str = "unwired_debt.json";
/// The file name of a repository's twin-debt list.
pub const TWIN_DEBT_FILE: &str = "twin_debt.json";
/// The schema tag of the unwired-row list.
pub const UNWIRED_SCHEMA: &str = "umst_unwired_debt_v1";
/// The schema tag of the twin-debt list.
pub const TWIN_DEBT_SCHEMA: &str = "umst_twin_debt_v1";

/// An order-preserving JSON value and its editor: the parity document is rewritten with its keys in their order,
/// one-space indentation and characters outside ASCII kept, as `json.dumps(…, indent=1, ensure_ascii=False)` writes.
pub mod ojson {
    use std::fmt::Write as _;

    /// A JSON value; a number keeps its source text.
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub enum OJson {
        Null,
        Bool(bool),
        Num(String),
        Str(String),
        Arr(Vec<OJson>),
        Obj(Vec<(String, OJson)>),
    }

    impl OJson {
        /// The value at `key` of an object.
        #[must_use]
        pub fn get(&self, key: &str) -> Option<&OJson> {
            match self {
                Self::Obj(pairs) => pairs.iter().find(|(k, _)| k == key).map(|(_, v)| v),
                _ => None,
            }
        }

        /// The mutable value at `key` of an object.
        pub fn get_mut(&mut self, key: &str) -> Option<&mut OJson> {
            match self {
                Self::Obj(pairs) => pairs.iter_mut().find(|(k, _)| k == key).map(|(_, v)| v),
                _ => None,
            }
        }

        /// Set `key` of an object: replaced in place when present, appended otherwise. `false` when not an object.
        pub fn set(&mut self, key: &str, value: OJson) -> bool {
            match self {
                Self::Obj(pairs) => {
                    match pairs.iter_mut().find(|(k, _)| k == key) {
                        Some((_, v)) => *v = value,
                        None => pairs.push((key.to_string(), value)),
                    }
                    true
                }
                _ => false,
            }
        }

        /// A string value.
        #[must_use]
        pub fn str(s: &str) -> Self {
            Self::Str(s.to_string())
        }

        /// The text of `json.dumps(self, indent=1, ensure_ascii=False)` and a final newline.
        #[must_use]
        pub fn render(&self) -> String {
            let mut out = String::new();
            self.write(&mut out, 0);
            out.push('\n');
            out
        }

        fn write(&self, out: &mut String, depth: usize) {
            let pad = |out: &mut String, d: usize| {
                out.push('\n');
                out.push_str(&" ".repeat(d));
            };
            match self {
                Self::Null => out.push_str("null"),
                Self::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
                Self::Num(n) => out.push_str(n),
                Self::Str(s) => write_string(out, s),
                Self::Arr(items) if items.is_empty() => out.push_str("[]"),
                Self::Arr(items) => {
                    out.push('[');
                    for (i, item) in items.iter().enumerate() {
                        if i > 0 {
                            out.push(',');
                        }
                        pad(out, depth + 1);
                        item.write(out, depth + 1);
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
                        write_string(out, k);
                        out.push_str(": ");
                        v.write(out, depth + 1);
                    }
                    pad(out, depth);
                    out.push('}');
                }
            }
        }
    }

    fn write_string(out: &mut String, s: &str) {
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
                c if (c as u32) < 0x20 => {
                    let _ = write!(out, "\\u{:04x}", c as u32);
                }
                c => out.push(c),
            }
        }
        out.push('"');
    }

    /// Parse JSON text, keeping key order and number text.
    ///
    /// # Errors
    ///
    /// The byte offset and what was expected there.
    pub fn parse(text: &str) -> Result<OJson, String> {
        let chars: Vec<char> = text.chars().collect();
        let mut p = Parser { s: &chars, i: 0 };
        let v = p.value()?;
        p.ws();
        if p.i != chars.len() {
            return Err(format!("trailing text at {}", p.i));
        }
        Ok(v)
    }

    struct Parser<'a> {
        s: &'a [char],
        i: usize,
    }

    impl Parser<'_> {
        fn ws(&mut self) {
            while self.s.get(self.i).is_some_and(|c| c.is_whitespace()) {
                self.i += 1;
            }
        }

        fn expect_char(&mut self, c: char) -> Result<(), String> {
            self.ws();
            if self.s.get(self.i) == Some(&c) {
                self.i += 1;
                Ok(())
            } else {
                Err(format!("expected {c:?} at {}", self.i))
            }
        }

        fn lit(&mut self, word: &str, v: OJson) -> Result<OJson, String> {
            let w: Vec<char> = word.chars().collect();
            if self.s.get(self.i..self.i + w.len()) == Some(&w[..]) {
                self.i += w.len();
                Ok(v)
            } else {
                Err(format!("expected {word} at {}", self.i))
            }
        }

        fn value(&mut self) -> Result<OJson, String> {
            self.ws();
            match self.s.get(self.i) {
                Some('{') => self.object(),
                Some('[') => self.array(),
                Some('"') => self.string().map(OJson::Str),
                Some('t') => self.lit("true", OJson::Bool(true)),
                Some('f') => self.lit("false", OJson::Bool(false)),
                Some('n') => self.lit("null", OJson::Null),
                Some(c) if *c == '-' || c.is_ascii_digit() => {
                    let start = self.i;
                    while self
                        .s
                        .get(self.i)
                        .is_some_and(|c| c.is_ascii_digit() || matches!(c, '-' | '+' | '.' | 'e' | 'E'))
                    {
                        self.i += 1;
                    }
                    Ok(OJson::Num(self.s[start..self.i].iter().collect()))
                }
                _ => Err(format!("expected a value at {}", self.i)),
            }
        }

        fn object(&mut self) -> Result<OJson, String> {
            self.expect_char('{')?;
            let mut pairs = Vec::new();
            self.ws();
            if self.s.get(self.i) == Some(&'}') {
                self.i += 1;
                return Ok(OJson::Obj(pairs));
            }
            loop {
                self.ws();
                let k = self.string()?;
                self.expect_char(':')?;
                let v = self.value()?;
                pairs.push((k, v));
                self.ws();
                match self.s.get(self.i) {
                    Some(',') => self.i += 1,
                    Some('}') => {
                        self.i += 1;
                        return Ok(OJson::Obj(pairs));
                    }
                    _ => return Err(format!("expected , or }} at {}", self.i)),
                }
            }
        }

        fn array(&mut self) -> Result<OJson, String> {
            self.expect_char('[')?;
            let mut items = Vec::new();
            self.ws();
            if self.s.get(self.i) == Some(&']') {
                self.i += 1;
                return Ok(OJson::Arr(items));
            }
            loop {
                items.push(self.value()?);
                self.ws();
                match self.s.get(self.i) {
                    Some(',') => self.i += 1,
                    Some(']') => {
                        self.i += 1;
                        return Ok(OJson::Arr(items));
                    }
                    _ => return Err(format!("expected , or ] at {}", self.i)),
                }
            }
        }

        fn hex4(&mut self) -> Result<u32, String> {
            let h: String = self
                .s
                .get(self.i..self.i + 4)
                .ok_or("short \\u escape")?
                .iter()
                .collect();
            self.i += 4;
            u32::from_str_radix(&h, 16).map_err(|e| e.to_string())
        }

        fn string(&mut self) -> Result<String, String> {
            self.expect_char('"')?;
            let mut out = String::new();
            loop {
                let c = *self.s.get(self.i).ok_or("unterminated string")?;
                self.i += 1;
                match c {
                    '"' => return Ok(out),
                    '\\' => {
                        let e = *self.s.get(self.i).ok_or("unterminated escape")?;
                        self.i += 1;
                        match e {
                            'n' => out.push('\n'),
                            't' => out.push('\t'),
                            'r' => out.push('\r'),
                            'b' => out.push('\u{8}'),
                            'f' => out.push('\u{c}'),
                            'u' => {
                                let hi = self.hex4()?;
                                let code = if (0xD800..0xDC00).contains(&hi) {
                                    self.lit("\\u", OJson::Null)?;
                                    let lo = self.hex4()?;
                                    0x10000 + ((hi - 0xD800) << 10) + (lo - 0xDC00)
                                } else {
                                    hi
                                };
                                out.push(char::from_u32(code).ok_or_else(|| format!("bad code point {code:x}"))?);
                            }
                            other => out.push(other),
                        }
                    }
                    c => out.push(c),
                }
            }
        }
    }
}

use ojson::OJson;

/// A row's consumer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Consumer {
    /// The Rust item that carries the row; `key` names the row's entry when the item is a law table.
    Item {
        krate: String,
        item: String,
        key: Option<String>,
    },
    /// A typed Absent naming the cell that will wire the row.
    Absent { cell: String },
}

impl Consumer {
    /// The consumer of a row's `consumer` value, or why it is malformed.
    ///
    /// # Errors
    ///
    /// A detail naming the shape that is wrong.
    pub fn parse(v: &serde_json::Value) -> Result<Self, String> {
        let s = |o: &serde_json::Value, k: &str| o.get(k).and_then(serde_json::Value::as_str).map(str::to_string);
        if let Some(absent) = v.get("absent") {
            return s(absent, "cell")
                .filter(|c| !c.is_empty())
                .map(|cell| Self::Absent { cell })
                .ok_or_else(|| format!("absent consumer {absent} names no cell"));
        }
        match (s(v, "crate"), s(v, "item")) {
            (Some(krate), Some(item)) if !krate.is_empty() && !item.is_empty() => Ok(Self::Item {
                krate,
                item,
                key: s(v, "key"),
            }),
            _ => Err(format!(
                "consumer {v} names neither {{crate, item}} nor {{absent: {{cell}}}}"
            )),
        }
    }

    /// The consumer as the parity document writes it.
    #[must_use]
    pub fn to_ojson(&self) -> OJson {
        match self {
            Self::Item { krate, item, key } => {
                let mut pairs = vec![
                    ("crate".to_string(), OJson::str(krate)),
                    ("item".to_string(), OJson::str(item)),
                ];
                if let Some(k) = key {
                    pairs.push(("key".to_string(), OJson::str(k)));
                }
                OJson::Obj(pairs)
            }
            Self::Absent { cell } => OJson::Obj(vec![(
                "absent".to_string(),
                OJson::Obj(vec![("cell".to_string(), OJson::str(cell))]),
            )]),
        }
    }
}

/// A law table: the crate and item that hold it, and the `(repository, row id)` of each entry.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LawTable {
    pub krate: String,
    pub item: String,
    pub entries: BTreeSet<(String, String)>,
}

/// The entries of the law table `item` (the last path component names the `const`) in the Rust source `text`: each
/// `law("repo", "row id", …)` between the const's `[` and its closing `];`.
///
/// # Errors
///
/// When the source declares no such const or the const has no entry.
pub fn law_table_entries(text: &str, item: &str) -> Result<BTreeSet<(String, String)>, String> {
    let name = item.rsplit_once("::").map_or(item, |(_, n)| n);
    let head = format!("const {name}:");
    let at = text
        .find(&head)
        .ok_or_else(|| format!("the source declares no const {name}"))?;
    let rest = &text[at..];
    let open = rest
        .find("= [")
        .ok_or_else(|| format!("const {name} is not an array"))?;
    let close = rest[open..]
        .find("];")
        .ok_or_else(|| format!("const {name} has no closing ];"))?
        + open;
    let re = regex::Regex::new(r#"law\(\s*"([^"]+)",\s*"([^"]+)""#).map_err(|e| e.to_string())?;
    let entries: BTreeSet<(String, String)> = re
        .captures_iter(&rest[open..close])
        .map(|c| (c[1].to_string(), c[2].to_string()))
        .collect();
    if entries.is_empty() {
        return Err(format!("const {name} has no law(…) entry"));
    }
    Ok(entries)
}

/// The JSON form of a twin kind in a language entry.
#[must_use]
pub fn twin_kind_ojson(k: &TwinKind) -> OJson {
    match k {
        TwinKind::Proved => OJson::str("Proved"),
        TwinKind::Spec => OJson::str("Spec"),
        TwinKind::Property => OJson::str("Property"),
        TwinKind::LiquidChecked => OJson::str("LiquidChecked"),
        TwinKind::LiquidUnchecked => OJson::str("LiquidUnchecked"),
        TwinKind::AxiomBacked { axioms } => OJson::Obj(vec![(
            "AxiomBacked".to_string(),
            OJson::Arr(axioms.iter().map(|a| OJson::str(a)).collect()),
        )]),
    }
}

/// The twin kind a language entry writes, or `None` when it writes none or one of no known form.
#[must_use]
pub fn written_twin_kind(v: &serde_json::Value) -> Option<TwinKind> {
    match v {
        serde_json::Value::String(s) => match s.as_str() {
            "Proved" => Some(TwinKind::Proved),
            "Spec" => Some(TwinKind::Spec),
            "Property" => Some(TwinKind::Property),
            "LiquidChecked" => Some(TwinKind::LiquidChecked),
            "LiquidUnchecked" => Some(TwinKind::LiquidUnchecked),
            _ => None,
        },
        serde_json::Value::Object(o) => {
            o.get("AxiomBacked")
                .and_then(serde_json::Value::as_array)
                .map(|a| TwinKind::AxiomBacked {
                    axioms: a
                        .iter()
                        .filter_map(serde_json::Value::as_str)
                        .map(str::to_string)
                        .collect(),
                })
        }
        _ => None,
    }
}

/// The kind of a row's Lean entry: a proof (`theorem`, `lemma`, `example`, `instance`) is Proved, an `axiom` or a
/// proof holding `sorry` is AxiomBacked, any other declaration is a Spec; `None` when the file does not declare it.
///
/// # Errors
///
/// When a scanner pattern does not compile.
pub fn lean_twin_kind(name: &str, text: &str) -> Result<Option<TwinKind>, String> {
    let short = name.rsplit_once('.').map_or(name, |(_, s)| s);
    let decl = lean_declarations("", text)
        .map_err(|e| e.to_string())?
        .into_iter()
        .find(|d| d.name == short);
    let Some(kind) = decl.map(|d| d.kind) else {
        return Ok(declared("lean", name, text).then_some(TwinKind::Spec));
    };
    Ok(Some(match kind {
        DeclKind::Axiom => TwinKind::AxiomBacked {
            axioms: vec![short.to_string()],
        },
        DeclKind::DefProp | DeclKind::AbbrevProp | DeclKind::StructureProp => TwinKind::Spec,
        DeclKind::Theorem | DeclKind::Lemma | DeclKind::Example | DeclKind::Instance => {
            let lines = crate::lean_scan::comment_free_lines(text);
            let head = regex::Regex::new(&format!(
                r"^\s*(?:@\[[^\]]*\]\s*)*(?:\w+\s+)*(?:theorem|lemma|instance)\s+(?:[\w.]*\.)?{}(?:[^\w']|$)",
                regex::escape(short)
            ))
            .map_err(|e| e.to_string())?;
            let next = regex::Regex::new(
                r"^(?:@\[|theorem |lemma |def |abbrev |example |instance |axiom |structure |inductive |class |end |namespace |section )",
            )
            .map_err(|e| e.to_string())?;
            let sorry = regex::Regex::new(r"\bsorry\b").map_err(|e| e.to_string())?;
            let at = lines.iter().position(|l| head.is_match(l));
            let body: Vec<&String> = at.map_or_else(Vec::new, |a| {
                std::iter::once(&lines[a])
                    .chain(lines[a + 1..].iter().take_while(|l| !next.is_match(l)))
                    .collect()
            });
            if body.iter().any(|l| sorry.is_match(l)) {
                TwinKind::AxiomBacked {
                    axioms: vec!["sorry".to_string()],
                }
            } else {
                TwinKind::Proved
            }
        }
    }))
}

/// The computed twin kinds of a row, by language; `None` for a language whose entry names no declaration.
///
/// # Errors
///
/// When a scanner pattern does not compile.
pub fn row_twin_kinds(
    row: &serde_json::Value,
    read: &dyn Fn(&str) -> Result<String, String>,
    ledger: &LiquidLedger,
) -> Result<BTreeMap<&'static str, Option<TwinKind>>, String> {
    let mut out = BTreeMap::new();
    for lang in LANGUAGES {
        let kind = match entry_of(row, lang) {
            Ok(Entry::Named { name, file }) => match read(&file) {
                Ok(text) if lang == "lean" => lean_twin_kind(&name, &text)?,
                Ok(text) => twin_kind_in(lang, &name, &file, &text, ledger).map_err(|e| e.to_string())?,
                Err(_) => None,
            },
            _ => None,
        };
        out.insert(lang, kind);
    }
    Ok(out)
}

/// Whether the twins of a row carry its Lean statement: a proved Lean statement needs proved twins, a Lean
/// definition needs definitions or proofs; an axiom-backed or missing entry carries nothing.
#[must_use]
pub fn row_carried(kinds: &BTreeMap<&'static str, Option<TwinKind>>) -> bool {
    let lean = kinds.get("lean").cloned().flatten();
    let needs_proof = match lean {
        Some(TwinKind::Proved) => true,
        Some(TwinKind::Spec) => false,
        _ => return false,
    };
    TWIN_LANGUAGES.iter().all(|l| match kinds.get(l).cloned().flatten() {
        Some(TwinKind::Proved | TwinKind::LiquidChecked) => true,
        Some(TwinKind::Spec) => !needs_proof,
        _ => false,
    })
}

/// A way a row falls short of the consumer and twin-kind rules.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RowFault {
    /// A row with no consumer that the unwired list does not hold.
    RowWithoutConsumer { id: String },
    /// Two or more rows share one id, so every reader that indexes rows by id (the census, the learn cycle, the
    /// consumer map) keeps one and drops the others.
    RowIdDuplicate { id: String, count: usize },
    /// A consumer of neither form.
    ConsumerMalformed { id: String, detail: String },
    /// An unwired entry the base list does not hold.
    UnwiredDebtGrew { id: String },
    /// A row with a consumer item listed as unwired.
    ConsumerRowListedUnwired { id: String },
    /// A twin-debt entry the base list does not hold.
    TwinDebtGrew { id: String },
    /// A row whose twins do not carry its statement and which the twin-debt list does not hold.
    RowTwinsShort { id: String, kinds: String },
    /// A language entry's written twin kind differs from the one computed from its source.
    TwinKindStale {
        id: String,
        language: &'static str,
        written: String,
        computed: String,
    },
    /// A law table pins the row, and the row's consumer does not name that entry (or the row is absent).
    TableEntryUnnamed { id: String, table: String },
    /// A consumer names a law table that holds no entry for the row.
    ConsumerNamesNoTableEntry { id: String, table: String },
    /// A consumer names a crate the workspace does not hold.
    ConsumerCrateAbsent { id: String, krate: String },
    /// A consumer names an item its crate does not declare public.
    ConsumerItemAbsent { id: String, krate: String, item: String },
    /// A consumer's key names a law table its crate holds no readable entry list for.
    LawTableUnreadable { id: String, table: String, detail: String },
}

impl fmt::Display for RowFault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::RowIdDuplicate { id, count } => {
                write!(f, "RowIdDuplicate: {count} rows carry the id {id}; each row needs its own id")
            }
            Self::RowWithoutConsumer { id } => {
                write!(
                    f,
                    "RowWithoutConsumer: {id} names no consumer and is not in {UNWIRED_FILE}"
                )
            }
            Self::ConsumerMalformed { id, detail } => write!(f, "ConsumerMalformed: {id}: {detail}"),
            Self::UnwiredDebtGrew { id } => {
                write!(
                    f,
                    "UnwiredDebtGrew: {id} was added to {UNWIRED_FILE}, which may only shrink"
                )
            }
            Self::ConsumerRowListedUnwired { id } => {
                write!(
                    f,
                    "ConsumerRowListedUnwired: {id} names a consumer item and is listed in {UNWIRED_FILE}"
                )
            }
            Self::TwinDebtGrew { id } => {
                write!(
                    f,
                    "TwinDebtGrew: {id} was added to {TWIN_DEBT_FILE}, which may only shrink"
                )
            }
            Self::RowTwinsShort { id, kinds } => {
                write!(f, "RowTwinsShort: {id}: the twins ({kinds}) do not carry the statement and it is not in {TWIN_DEBT_FILE}")
            }
            Self::TwinKindStale {
                id,
                language,
                written,
                computed,
            } => write!(
                f,
                "TwinKindStale: {id}: {language} writes twin_kind {written}, its source is {computed}"
            ),
            Self::TableEntryUnnamed { id, table } => {
                write!(
                    f,
                    "TableEntryUnnamed: {table} pins {id}, whose consumer does not name that entry"
                )
            }
            Self::ConsumerNamesNoTableEntry { id, table } => {
                write!(
                    f,
                    "ConsumerNamesNoTableEntry: {id} names {table}, which holds no entry for it"
                )
            }
            Self::ConsumerCrateAbsent { id, krate } => {
                write!(
                    f,
                    "ConsumerCrateAbsent: {id} names crate {krate}, which the workspace does not hold"
                )
            }
            Self::ConsumerItemAbsent { id, krate, item } => {
                write!(
                    f,
                    "ConsumerItemAbsent: {id} names {krate}::{item}, which its crate does not declare public"
                )
            }
            Self::LawTableUnreadable { id, table, detail } => {
                write!(f, "LawTableUnreadable: {id} names a key of {table}: {detail}")
            }
        }
    }
}

fn show(k: &Option<TwinKind>) -> String {
    k.as_ref().map_or_else(|| "absent".to_string(), ToString::to_string)
}

fn kinds_text(kinds: &BTreeMap<&'static str, Option<TwinKind>>) -> String {
    kinds
        .iter()
        .map(|(l, k)| format!("{l} {}", show(k)))
        .collect::<Vec<_>>()
        .join(", ")
}

/// The ids of a debt list of `schema`.
///
/// # Errors
///
/// When the document is not such a list.
pub fn parse_id_list(doc: &serde_json::Value, schema: &str) -> Result<BTreeSet<String>, String> {
    if doc.get("schema").and_then(serde_json::Value::as_str) != Some(schema) {
        return Err(format!("schema is not {schema}"));
    }
    doc.get("entries")
        .and_then(serde_json::Value::as_array)
        .ok_or_else(|| "no `entries` array".to_string())?
        .iter()
        .map(|e| {
            e.get("id")
                .and_then(serde_json::Value::as_str)
                .map(str::to_string)
                .ok_or_else(|| format!("entry {e} has no string `id`"))
        })
        .collect()
}

/// Everything the row check reads.
pub struct RowInput<'a> {
    /// The repository name the law-table entries are matched against (`umst-formal`, `umst-formal-double-slit`).
    pub repo: &'a str,
    pub doc: &'a serde_json::Value,
    pub unwired: Option<&'a BTreeSet<String>>,
    pub base_unwired: Option<&'a BTreeSet<String>>,
    pub twin_debt: Option<&'a BTreeSet<String>>,
    pub base_twin_debt: Option<&'a BTreeSet<String>>,
    pub tables: &'a [LawTable],
    pub read: &'a dyn Fn(&str) -> Result<String, String>,
}

/// What the row check measured.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct RowReport {
    pub rows: usize,
    pub consumed: usize,
    pub absent_consumer: usize,
    pub unwired: usize,
    pub twins_carried: usize,
    pub twin_debt: usize,
    pub faults: Vec<RowFault>,
}

impl RowReport {
    /// The summary line.
    #[must_use]
    pub fn summary(&self, repo: &str) -> String {
        format!(
            "parity rows: {repo}: {} rows; consumer item {}, consumer Absent {}, unwired {}; twins carry the statement {}, twin debt {}; refused {}",
            self.rows, self.consumed, self.absent_consumer, self.unwired, self.twins_carried, self.twin_debt, self.faults.len()
        )
    }
}

fn ids(doc: &serde_json::Value) -> Result<Vec<(String, &serde_json::Value)>, String> {
    doc.get("statements")
        .and_then(serde_json::Value::as_array)
        .ok_or_else(|| "no `statements` array".to_string())?
        .iter()
        .map(|s| {
            s.get("id")
                .and_then(serde_json::Value::as_str)
                .map(|id| (id.to_string(), s))
                .ok_or_else(|| "a statement has no string `id`".to_string())
        })
        .collect()
}

/// The consumer and twin-kind faults of the rows.
///
/// # Errors
///
/// When the document has no statements, a statement has no id, or a scanner pattern does not compile.
pub fn row_faults(input: &RowInput<'_>) -> Result<RowReport, String> {
    let rows = ids(input.doc)?;
    let ledger = liquid_ledger(input.read).map_err(|e| e.to_string())?;
    let listed = |set: Option<&BTreeSet<String>>, id: &str| set.is_some_and(|s| s.contains(id));
    let mut r = RowReport {
        rows: rows.len(),
        ..RowReport::default()
    };
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    for (id, _) in &rows {
        *counts.entry(id.as_str()).or_insert(0) += 1;
    }
    r.faults.extend(counts.into_iter().filter(|(_, n)| *n > 1).map(|(id, count)| RowFault::RowIdDuplicate {
        id: id.to_string(),
        count,
    }));
    let mut consumers: BTreeMap<String, Consumer> = BTreeMap::new();
    for (id, row) in &rows {
        match row.get("consumer") {
            None | Some(serde_json::Value::Null) => {
                if listed(input.unwired, id) {
                    r.unwired += 1;
                } else {
                    r.faults.push(RowFault::RowWithoutConsumer { id: id.clone() });
                }
            }
            Some(v) => match Consumer::parse(v) {
                Err(detail) => r.faults.push(RowFault::ConsumerMalformed { id: id.clone(), detail }),
                Ok(c) => {
                    match &c {
                        Consumer::Item { .. } => {
                            r.consumed += 1;
                            if listed(input.unwired, id) {
                                r.faults.push(RowFault::ConsumerRowListedUnwired { id: id.clone() });
                            }
                        }
                        Consumer::Absent { .. } => r.absent_consumer += 1,
                    }
                    consumers.insert(id.clone(), c);
                }
            },
        }
        let kinds = row_twin_kinds(row, input.read, &ledger)?;
        for lang in LANGUAGES {
            let computed = kinds.get(lang).cloned().flatten();
            let written = row.get(lang).and_then(|e| e.get("twin_kind"));
            let written_kind = written.and_then(written_twin_kind);
            if written_kind != computed {
                r.faults.push(RowFault::TwinKindStale {
                    id: id.clone(),
                    language: lang,
                    written: written.map_or_else(|| "absent".to_string(), ToString::to_string),
                    computed: show(&computed),
                });
            }
        }
        if row_carried(&kinds) {
            r.twins_carried += 1;
        } else if listed(input.twin_debt, id) {
            r.twin_debt += 1;
        } else {
            r.faults.push(RowFault::RowTwinsShort {
                id: id.clone(),
                kinds: kinds_text(&kinds),
            });
        }
    }
    let grew = |now: Option<&BTreeSet<String>>, base: Option<&BTreeSet<String>>| -> Vec<String> {
        match (now, base) {
            (Some(n), Some(b)) => n.difference(b).cloned().collect(),
            _ => Vec::new(),
        }
    };
    r.faults.extend(
        grew(input.unwired, input.base_unwired)
            .into_iter()
            .map(|id| RowFault::UnwiredDebtGrew { id }),
    );
    r.faults.extend(
        grew(input.twin_debt, input.base_twin_debt)
            .into_iter()
            .map(|id| RowFault::TwinDebtGrew { id }),
    );
    for t in input.tables {
        let table = format!("{}::{}", t.krate, t.item);
        for (_, id) in t.entries.iter().filter(|(repo, _)| repo == input.repo) {
            let names = matches!(consumers.get(id), Some(Consumer::Item { krate, item, key })
                if *krate == t.krate && *item == t.item && key.as_deref() == Some(id.as_str()));
            if !names {
                r.faults.push(RowFault::TableEntryUnnamed {
                    id: id.clone(),
                    table: table.clone(),
                });
            }
        }
        for (id, c) in &consumers {
            if let Consumer::Item { krate, item, key } = c {
                let in_table = key
                    .as_ref()
                    .is_some_and(|k| k == id && t.entries.contains(&(input.repo.to_string(), k.clone())));
                if *krate == t.krate && *item == t.item && !in_table {
                    r.faults.push(RowFault::ConsumerNamesNoTableEntry {
                        id: id.clone(),
                        table: table.clone(),
                    });
                }
            }
        }
    }
    Ok(r)
}

/// The consumers a write gives rows that have none: each law-table entry of `repo`, then each census-consumed row.
#[must_use]
pub fn consumers_to_write(
    repo: &str,
    tables: &[LawTable],
    census: &BTreeMap<String, (String, String)>,
) -> BTreeMap<String, Consumer> {
    let mut out = BTreeMap::new();
    for (id, (krate, item)) in census {
        out.insert(
            id.clone(),
            Consumer::Item {
                krate: krate.clone(),
                item: item.clone(),
                key: None,
            },
        );
    }
    for t in tables {
        for (_, id) in t.entries.iter().filter(|(r, _)| r == repo) {
            out.insert(
                id.clone(),
                Consumer::Item {
                    krate: t.krate.clone(),
                    item: t.item.clone(),
                    key: Some(id.clone()),
                },
            );
        }
    }
    out
}

/// Rewrite the parity document: the computed twin kind on every language entry, and `consumers` on rows that have
/// no consumer. Returns the ids of rows still without a consumer and of rows whose twins do not carry them.
///
/// # Errors
///
/// When the document has no statements or a scanner pattern does not compile.
pub fn write_rows(
    doc: &mut OJson,
    consumers: &BTreeMap<String, Consumer>,
    read: &dyn Fn(&str) -> Result<String, String>,
) -> Result<(BTreeSet<String>, BTreeSet<String>), String> {
    let ledger = liquid_ledger(read).map_err(|e| e.to_string())?;
    let mut unwired = BTreeSet::new();
    let mut short = BTreeSet::new();
    let Some(OJson::Arr(statements)) = doc.get_mut("statements") else {
        return Err("no `statements` array".to_string());
    };
    for st in statements.iter_mut() {
        let text = st.render();
        let value: serde_json::Value = serde_json::from_str(&text).map_err(|e| e.to_string())?;
        let id = value
            .get("id")
            .and_then(serde_json::Value::as_str)
            .ok_or("a statement has no string `id`")?
            .to_string();
        let kinds = row_twin_kinds(&value, read, &ledger)?;
        for lang in LANGUAGES {
            if let (Some(entry), Some(Some(k))) = (st.get_mut(lang), kinds.get(lang)) {
                if entry.get("name").is_some() {
                    entry.set("twin_kind", twin_kind_ojson(k));
                }
            }
        }
        if !row_carried(&kinds) {
            short.insert(id.clone());
        }
        let has = value.get("consumer").is_some_and(|c| !c.is_null());
        if !has {
            match consumers.get(&id) {
                Some(c) => {
                    st.set("consumer", c.to_ojson());
                }
                None => {
                    unwired.insert(id);
                }
            }
        }
    }
    Ok((unwired, short))
}

/// The id-list document of `schema`.
#[must_use]
pub fn id_list_document(schema: &str, rule: &str, generated_from: &str, ids: &BTreeSet<String>) -> OJson {
    OJson::Obj(vec![
        ("schema".to_string(), OJson::str(schema)),
        ("rule".to_string(), OJson::str(rule)),
        ("generated_from".to_string(), OJson::str(generated_from)),
        ("count".to_string(), OJson::Num(ids.len().to_string())),
        (
            "entries".to_string(),
            OJson::Arr(
                ids.iter()
                    .map(|id| OJson::Obj(vec![("id".to_string(), OJson::str(id))]))
                    .collect(),
            ),
        ),
    ])
}

/// The list a write keeps: the computed ids with no existing list, else the existing ids still computed (shrink).
#[must_use]
pub fn shrink(existing: Option<&BTreeSet<String>>, computed: &BTreeSet<String>) -> BTreeSet<String> {
    match existing {
        None => computed.clone(),
        Some(old) => old.intersection(computed).cloned().collect(),
    }
}

/// The Rust sources of a crate: each `.rs` file under its `src/`, by path relative to the crate.
pub type CrateSources = Vec<(String, String)>;

/// The module a source path declares: its file stem, or its directory for a `mod.rs`.
fn module_of(path: &str) -> &str {
    let stem = path.trim_end_matches(".rs");
    match stem.rsplit_once('/') {
        Some((dir, "mod")) => dir.rsplit_once('/').map_or(dir, |(_, m)| m),
        Some((_, file)) => file,
        None => stem,
    }
}

/// The source of `sources` that declares `item` public: the last path component is declared with `pub` (a `const`,
/// `static`, `fn`, `struct`, `enum`, `type` or `trait`), in the module the preceding component names when there is
/// one.
///
/// # Errors
///
/// When a scanner pattern does not compile.
pub fn public_declaration<'a>(sources: &'a CrateSources, item: &str) -> Result<Option<&'a (String, String)>, String> {
    let (module, name) = match item.rsplit_once("::") {
        Some((path, name)) => (Some(path.rsplit_once("::").map_or(path, |(_, m)| m)), name),
        None => (None, item),
    };
    let re = regex::Regex::new(&format!(
        r"(?m)^\s*pub\s+(?:(?:const|async|unsafe|extern)\s+)*(?:const|static|fn|struct|enum|type|trait)\s+{}\b",
        regex::escape(name)
    ))
    .map_err(|e| e.to_string())?;
    Ok(sources
        .iter()
        .filter(|(path, _)| module.is_none_or(|m| module_of(path) == m))
        .find(|(_, text)| re.is_match(text)))
}

/// Resolve every consumer item of the document against its crate's public items, and read the law table each keyed
/// consumer names from its crate: the refusals, and the tables read.
///
/// # Errors
///
/// When the document has no statements or a scanner pattern does not compile.
pub fn resolve_consumers(
    doc: &serde_json::Value,
    sources_of: &dyn Fn(&str) -> Option<CrateSources>,
) -> Result<(Vec<RowFault>, Vec<LawTable>), String> {
    let mut faults = Vec::new();
    let mut tables: BTreeMap<(String, String), LawTable> = BTreeMap::new();
    let mut cache: BTreeMap<String, Option<CrateSources>> = BTreeMap::new();
    for (id, row) in ids(doc)? {
        let Some(Ok(Consumer::Item { krate, item, key })) = row.get("consumer").map(Consumer::parse) else {
            continue;
        };
        let sources = cache.entry(krate.clone()).or_insert_with(|| sources_of(&krate));
        let Some(sources) = sources.as_ref() else {
            faults.push(RowFault::ConsumerCrateAbsent { id, krate });
            continue;
        };
        let Some((_, text)) = public_declaration(sources, &item)? else {
            faults.push(RowFault::ConsumerItemAbsent { id, krate, item });
            continue;
        };
        if key.is_some() && !tables.contains_key(&(krate.clone(), item.clone())) {
            match law_table_entries(text, &item) {
                Ok(entries) => {
                    tables.insert(
                        (krate.clone(), item.clone()),
                        LawTable {
                            krate: krate.clone(),
                            item: item.clone(),
                            entries,
                        },
                    );
                }
                Err(detail) => faults.push(RowFault::LawTableUnreadable {
                    id,
                    table: format!("{krate}::{item}"),
                    detail,
                }),
            }
        }
    }
    Ok((faults, tables.into_values().collect()))
}
