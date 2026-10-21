// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! Required rows: the parity rows a formal cell's proof names must be present in `formal_parity.json` with an entry
//! in each of Lean, Coq, Agda and Haskell, so that a proof can fail without its rows (the formal preflight alone
//! passes a repository that lacks them).
//!
//! Composition. Types: [`RequireFault`] is a sum with one variant per way a row falls short, and an unreadable entry
//! is a variant, never a skipped row. Category: [`require_rows`] is a total function from the parity document and the
//! required ids to the list of faults; the list of several ids is the concatenation of the lists of each (the free
//! monoid), so `require_rows(a ++ b) = require_rows(a) ++ require_rows(b)`. Graph: the module adds no crate edge; it
//! reads the entry sum of the crate root. Exact arithmetic: none beyond counts. Lambda: pure; the command line in the
//! crate root is the only edge that reads the file.

use crate::{entry_of, Entry, ParityFault, LANGUAGES};
use serde_json::Value;
use std::fmt;

/// How a required row falls short.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RequireFault {
    /// No statement of the document has the id.
    RowAbsent { id: String },
    /// The row has no entry for the language.
    LanguageMissing { id: String, lang: &'static str },
    /// The row states that the language cannot state it (the reason is the entry's `absent` value).
    LanguageAbsent { id: String, lang: &'static str },
    /// The row's entry for the language does not have the shape the check reads.
    EntryMalformed { id: String, detail: String },
}

impl fmt::Display for RequireFault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::RowAbsent { id } => write!(f, "required row {id} is absent from formal_parity.json"),
            Self::LanguageMissing { id, lang } => write!(f, "required row {id} lacks its {lang} entry"),
            Self::LanguageAbsent { id, lang } => {
                write!(f, "required row {id} marks its {lang} entry absent")
            }
            Self::EntryMalformed { id, detail } => write!(f, "required row {id} has a malformed entry: {detail}"),
        }
    }
}

/// The faults of the required rows `ids` in the parity document `doc`: each id must name a statement whose Lean,
/// Coq, Agda and Haskell entries are all named declarations.
#[must_use]
pub fn require_rows(doc: &Value, ids: &[String]) -> Vec<RequireFault> {
    let statements = doc
        .get("statements")
        .and_then(Value::as_array)
        .map_or(&[][..], Vec::as_slice);
    ids.iter()
        .flat_map(|id| {
            let Some(statement) = statements
                .iter()
                .find(|s| s.get("id").and_then(Value::as_str) == Some(id.as_str()))
            else {
                return vec![RequireFault::RowAbsent { id: id.clone() }];
            };
            LANGUAGES
                .iter()
                .filter_map(|lang| match entry_of(statement, lang) {
                    Ok(Entry::Named { .. }) => None,
                    Ok(Entry::Missing) => Some(RequireFault::LanguageMissing { id: id.clone(), lang }),
                    Ok(Entry::Absent) => Some(RequireFault::LanguageAbsent { id: id.clone(), lang }),
                    Err(ParityFault::Malformed { detail }) => {
                        Some(RequireFault::EntryMalformed { id: id.clone(), detail })
                    }
                    Err(other) => Some(RequireFault::EntryMalformed {
                        id: id.clone(),
                        detail: other.to_string(),
                    }),
                })
                .collect::<Vec<_>>()
        })
        .collect()
}
