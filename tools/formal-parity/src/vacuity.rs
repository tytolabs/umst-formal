// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! Vacuity: no statement in the scoped Lean modules holds by `True` (FORMAL-CRYPTO-NO-VACUOUS-STATEMENT).
//!
//! Composition. Types: each way a statement is vacuous is a variant of [`VacuityFault`], carrying file and line.
//! Category: [`vacuity`] is a total function from one source text to its faults; the faults of several files are the
//! concatenation of each file's (the free monoid). Graph: the module reads only the crate root's
//! [`crate::lean_scan::comment_free_lines`]. Exact arithmetic: none beyond line numbers. Lambda: pure; reading files is
//! the command edge in the crate root.
//!
//! The scan is syntactic over comment-free lines, so prose that quotes `∨ True` in a comment or docstring is not a
//! statement. A spelling that hides `True` (a definition unfolding to it) is outside a syntactic scan; the cell names
//! an elaborated Lean audit for that case.

use std::fmt;

/// How a scoped statement is vacuous.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VacuityFault {
    /// A disjunct `True` (`P ∨ True` or `True ∨ P`): the disjunction holds without content.
    TrueDisjunct { file: String, line: usize },
    /// A conclusion `True` (`… → True` or a declaration typed `: True`) outside a structure.
    TrueConclusion { file: String, line: usize },
    /// A structure field typed `True`.
    TrueField { file: String, line: usize },
    /// A `Prop` slot assigned `True` (`field := True`).
    TrueAssigned { file: String, line: usize },
}

impl fmt::Display for VacuityFault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (kind, file, line) = match self {
            Self::TrueDisjunct { file, line } => ("TrueDisjunct", file, line),
            Self::TrueConclusion { file, line } => ("TrueConclusion", file, line),
            Self::TrueField { file, line } => ("TrueField", file, line),
            Self::TrueAssigned { file, line } => ("TrueAssigned", file, line),
        };
        write!(f, "{kind}: {file}:{line}")
    }
}

fn ident_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_' || c == '\'' || c == '.' || c == '!' || c == '?'
}

/// The faults of one Lean source `text`, named `file` in each fault.
#[must_use]
pub fn vacuity(text: &str, file: &str) -> Vec<VacuityFault> {
    let mut faults = Vec::new();
    let mut in_structure = false;
    for (idx, line) in crate::lean_scan::comment_free_lines(text).iter().enumerate() {
        let n = idx + 1;
        let trimmed = line.trim_start();
        if !line.starts_with(' ') && !trimmed.is_empty() {
            in_structure = trimmed.starts_with("structure ") || trimmed.starts_with("class ");
        }
        let chars: Vec<char> = line.chars().collect();
        let mut i = 0;
        while i + 4 <= chars.len() {
            let is_true = chars[i..i + 4] == ['T', 'r', 'u', 'e']
                && (i == 0 || !ident_char(chars[i - 1]))
                && chars.get(i + 4).is_none_or(|c| !ident_char(*c));
            if is_true {
                let before: String = chars[..i].iter().collect::<String>().trim_end().to_string();
                let after: String = chars[i + 4..].iter().collect::<String>().trim_start().to_string();
                let fault = if before.ends_with('∨') || after.starts_with('∨') {
                    Some(VacuityFault::TrueDisjunct { file: file.to_string(), line: n })
                } else if before.ends_with(":=") {
                    Some(VacuityFault::TrueAssigned { file: file.to_string(), line: n })
                } else if before.ends_with(':') && in_structure {
                    Some(VacuityFault::TrueField { file: file.to_string(), line: n })
                } else if before.ends_with(':') || before.ends_with('→') {
                    Some(VacuityFault::TrueConclusion { file: file.to_string(), line: n })
                } else {
                    None
                };
                faults.extend(fault);
                i += 4;
            } else {
                i += 1;
            }
        }
    }
    faults
}
