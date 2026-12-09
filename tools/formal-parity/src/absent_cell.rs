// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! An absent consumer names an open cell: a row whose consumer is `{"absent": {"cell": C}}` passes
//! `coverage --require-clean` only when C is filed in the worklist and still open.
//!
//! Filed means C is the `id` of an entry of some `items[].cells[]` of the worklist. Whether a filed cell is open is
//! decided in this order, so that a closed cell never reads as open:
//!
//! 1. The worklist row decides first: a row umst-adk reads as not live is closed by its [`RowClosure`], whatever
//!    status file exists or does not. A row carrying the key `removed_at` is closed `REMOVED` (umst-adk
//!    `worklist_snapshot.rs` `is_live`, which reads a row carrying `removed_at` or `superseded_by` as not live;
//!    `worklist_apply.rs` writes `removed_at` when it removes a cell). A row carrying `superseded_by` or
//!    `superseded_at` is closed `SUPERSEDED` (`worklist_apply.rs` `is_superseded`; `worklist_correct.rs` writes
//!    `superseded_at`). The key's presence decides, whatever its value, so `"removed_at": null` and
//!    `"superseded_by": null` close the row too: umst-adk tests presence the same way (`is_live` uses `contains_key`,
//!    `is_superseded` and `cell_admission.rs` use `get(..).is_some()`). A row carrying both kinds of key is `REMOVED`.
//! 2. Otherwise every status directory is searched for `<dir>/<C>.json`, as umst-adk's `paths.rs` `all_status_dirs`
//!    (the ADK and the GDK receipt directories) is scanned by fold, validate-status-dir and hygiene. The cell is closed
//!    when the first word of its `status` parses as a [`ClosedStatus`] (umst-adk `overlap_alert.rs`, `closes`), and
//!    open when no directory holds its file or the status does not close. A cell found in two directories with
//!    different statuses is the refusal [`AbsentCellRefusal::CellStatusConflict`]; copies that agree are one reading.
//!
//! The search is chosen over the routing of umst-adk's `paths.rs` `try_cell_status_rel` (a `GDK-` cell reads only
//! `outputs/gdk/_cell_status`, every other cell only `outputs/adk/_cell_status`) because routing reads a receipt
//! written into the other directory as absent, so a closed cell would read as open: on 8 December 2026 the worklist
//! filed four cells whose COMPLETE receipt sits only in the other directory, and two whose COMPLETE receipt sits in
//! both. The rules are restated here so that this crate takes no dependency on umst-adk, which lies above it in the
//! layer ranks.
//!
//! A cell filed and closed has closed without wiring the row: its fault is
//! [`AbsentConsumerFault::ConsumerRowListedUnwired`] (not to be confused with the row fault of the same name in
//! [`crate::consumer::RowFault`], an item consumer listed in `unwired_debt.json`); a cell not filed is
//! [`AbsentConsumerFault::ConsumerCellAbsent`].
//!
//! Composition. Types: [`FiledCells`] holds the open cells and the closed cells with their status; each way an input
//! cannot be read is a variant of [`AbsentCellRefusal`] and each way an absent consumer falls short a variant of
//! [`AbsentConsumerFault`]: an unpaired flag, an unreadable worklist, a malformed status file or two conflicting ones
//! is a value, never a panic and never an empty default. Category: [`judge`] is a total function of the row, the cell
//! and the filed cells. Graph: no crate edge beyond `serde_json`. Exact arithmetic: none. Lambda: [`judge`] and
//! [`pair_flags`] are pure; [`read_worklist`] and [`filed_cells`] are the edge that reads files.

use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::{Path, PathBuf};

/// A status that closes a cell: the closed set of umst-adk `overlap_alert.rs:447` `closes`, which matches the first
/// whitespace-separated word of a receipt's `status` against `COMPLETE`, `COMPLETE-PENDING` and `SUPERSEDED`. Every
/// other first word, `COMPLETED` among them, and an empty status are open.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ClosedStatus {
    /// `COMPLETE`.
    Complete,
    /// `COMPLETE-PENDING`.
    CompletePending,
    /// `SUPERSEDED`; also the status of a filed cell whose worklist row is superseded.
    Superseded,
}

impl ClosedStatus {
    /// Every closing status.
    pub const ALL: [Self; 3] = [Self::Complete, Self::CompletePending, Self::Superseded];

    /// The word a receipt writes for the status.
    #[must_use]
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Complete => "COMPLETE",
            Self::CompletePending => "COMPLETE-PENDING",
            Self::Superseded => "SUPERSEDED",
        }
    }

    /// The closing status the first whitespace-separated word of `status` names, or `None` when the cell is open:
    /// total over every string (umst-adk `overlap_alert.rs:447` `closes`).
    #[must_use]
    pub fn parse(status: &str) -> Option<Self> {
        match status.split_whitespace().next() {
            Some("COMPLETE") => Some(Self::Complete),
            Some("COMPLETE-PENDING") => Some(Self::CompletePending),
            Some("SUPERSEDED") => Some(Self::Superseded),
            _ => None,
        }
    }
}

/// The worklist row keys whose presence supersedes a cell whatever its status file says (umst-adk
/// `worklist_apply.rs` `is_superseded`).
pub const SUPERSEDING_FIELDS: [&str; 2] = ["superseded_by", "superseded_at"];

/// The worklist row keys whose presence removes a cell whatever its status file says (umst-adk `worklist_snapshot.rs`
/// `is_live`).
pub const REMOVING_FIELDS: [&str; 1] = ["removed_at"];

/// Why a worklist row closes its cell whatever its status files say: the row is not live for umst-adk.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum RowClosure {
    /// The row carries `removed_at` (umst-adk `worklist_snapshot.rs` `is_live`).
    Removed,
    /// The row carries `superseded_by` or `superseded_at` (umst-adk `worklist_apply.rs` `is_superseded`).
    Superseded,
}

impl RowClosure {
    /// Every row closure, in the order a row is tested: a row both removed and superseded is removed.
    pub const ALL: [Self; 2] = [Self::Removed, Self::Superseded];

    /// The row keys whose presence, a null value included, closes the row this way.
    #[must_use]
    pub fn fields(self) -> &'static [&'static str] {
        match self {
            Self::Removed => &REMOVING_FIELDS,
            Self::Superseded => &SUPERSEDING_FIELDS,
        }
    }

    /// The status a cell closed this way is listed with.
    #[must_use]
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Removed => "REMOVED",
            Self::Superseded => ClosedStatus::Superseded.as_str(),
        }
    }

    /// The closure of a worklist row, or `None` when the row is live: total over every JSON value.
    #[must_use]
    pub fn of(row: &Value) -> Option<Self> {
        Self::ALL.into_iter().find(|c| c.fields().iter().any(|k| row.get(*k).is_some()))
    }
}

/// The cells the worklist files, split into open and closed.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct FiledCells {
    /// The filed cells that are open.
    pub open: BTreeSet<String>,
    /// The filed cells that are closed, each with its status (the [`RowClosure`] word for a row that is not live).
    pub closed: BTreeMap<String, String>,
}

/// An input the absent-cell check cannot read.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AbsentCellRefusal {
    /// One of `--worklist` and `--cell-status` is named without the other.
    FlagsUnpaired { named: &'static str, missing: &'static str },
    /// The worklist file does not read.
    WorklistUnreadable { path: String, detail: String },
    /// The worklist is not JSON or not the shape the check reads.
    WorklistMalformed { detail: String },
    /// A status directory is not a readable directory.
    CellStatusDirUnreadable { path: String, detail: String },
    /// A status file exists and does not read.
    CellStatusUnreadable { cell: String, path: String, detail: String },
    /// A status file is not JSON or has no string `status`.
    CellStatusMalformed { cell: String, path: String, detail: String },
    /// Two status directories hold a file for the cell and their statuses differ.
    CellStatusConflict { cell: String, readings: Vec<(String, String)> },
}

impl fmt::Display for AbsentCellRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::FlagsUnpaired { named, missing } => {
                write!(f, "FlagsUnpaired: {named} is named without {missing}; pass both or neither")
            }
            Self::WorklistUnreadable { path, detail } => write!(f, "WorklistUnreadable: {path}: {detail}"),
            Self::WorklistMalformed { detail } => write!(f, "WorklistMalformed: {detail}"),
            Self::CellStatusDirUnreadable { path, detail } => write!(f, "CellStatusDirUnreadable: {path}: {detail}"),
            Self::CellStatusUnreadable { cell, path, detail } => {
                write!(f, "CellStatusUnreadable: {cell}: {path}: {detail}")
            }
            Self::CellStatusMalformed { cell, path, detail } => {
                write!(f, "CellStatusMalformed: {cell}: {path}: {detail}")
            }
            Self::CellStatusConflict { cell, readings } => {
                let shown: Vec<String> = readings.iter().map(|(p, s)| format!("{p} says {s}")).collect();
                write!(f, "CellStatusConflict: {cell}: {}", shown.join("; "))
            }
        }
    }
}

/// How a row's absent consumer falls short.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AbsentConsumerFault {
    /// The cell the row names is not filed in the worklist.
    ConsumerCellAbsent { row: String, cell: String },
    /// The cell the row names is filed and closed, so it closed without wiring the row.
    ConsumerRowListedUnwired { row: String, cell: String, status: String },
}

impl fmt::Display for AbsentConsumerFault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ConsumerCellAbsent { row, cell } => write!(
                f,
                "ConsumerCellAbsent: row {row} names the absent consumer cell {cell}, which the worklist does not file"
            ),
            Self::ConsumerRowListedUnwired { row, cell, status } => write!(
                f,
                "ConsumerRowListedUnwired: row {row} names the absent consumer cell {cell}, which closed {status} without wiring it"
            ),
        }
    }
}

/// The paired flags: the worklist and its status directories (one or more), or neither.
///
/// # Errors
///
/// [`AbsentCellRefusal::FlagsUnpaired`] when the worklist is named with no status directory, or a status directory
/// with no worklist.
pub fn pair_flags<'a>(
    worklist: Option<&'a str>,
    cell_status: &'a [String],
) -> Result<Option<(&'a str, &'a [String])>, AbsentCellRefusal> {
    match (worklist, cell_status.is_empty()) {
        (Some(w), false) => Ok(Some((w, cell_status))),
        (None, true) => Ok(None),
        (Some(_), true) => Err(AbsentCellRefusal::FlagsUnpaired { named: "--worklist", missing: "--cell-status" }),
        (None, false) => Err(AbsentCellRefusal::FlagsUnpaired { named: "--cell-status", missing: "--worklist" }),
    }
}

/// The worklist document at `path`.
///
/// # Errors
///
/// [`AbsentCellRefusal::WorklistUnreadable`] when the file does not read, [`AbsentCellRefusal::WorklistMalformed`]
/// when it is not JSON.
pub fn read_worklist(path: &Path) -> Result<Value, AbsentCellRefusal> {
    let text = std::fs::read_to_string(path).map_err(|e| AbsentCellRefusal::WorklistUnreadable {
        path: path.display().to_string(),
        detail: e.to_string(),
    })?;
    serde_json::from_str(&text).map_err(|e| AbsentCellRefusal::WorklistMalformed {
        detail: format!("{}: not JSON: {e}", path.display()),
    })
}

/// Whether a status closes a cell: its first word parses as a [`ClosedStatus`].
#[must_use]
pub fn closes(status: &str) -> bool {
    ClosedStatus::parse(status).is_some()
}

/// A filed cell: its id and why its worklist row closes it, if it does.
struct FiledRow {
    id: String,
    closure: Option<RowClosure>,
}

/// The cells the worklist files, in its order.
fn filed_rows(worklist: &Value) -> Result<Vec<FiledRow>, AbsentCellRefusal> {
    let malformed = |detail: String| AbsentCellRefusal::WorklistMalformed { detail };
    let items = worklist
        .get("items")
        .and_then(Value::as_array)
        .ok_or_else(|| malformed("the worklist has no items array".to_string()))?;
    let mut rows = Vec::new();
    for (i, item) in items.iter().enumerate() {
        // An item without cells files none; a `cells` that is not an array is malformed.
        let Some(cells) = item.get("cells") else { continue };
        let cells = cells
            .as_array()
            .ok_or_else(|| malformed(format!("items[{i}].cells is not an array")))?;
        for (j, cell) in cells.iter().enumerate() {
            let id = cell
                .get("id")
                .and_then(Value::as_str)
                .filter(|id| !id.is_empty())
                .ok_or_else(|| malformed(format!("items[{i}].cells[{j}] has no string id")))?;
            // The id names a file of a status directory (umst-adk `paths.rs` `cell_id_admits`): a separator,
            // whitespace or a dot segment would name another path.
            if id.chars().any(|c| c == '/' || c == '\\' || c.is_whitespace()) || id == "." || id == ".." {
                return Err(malformed(format!("items[{i}].cells[{j}] id {id} is not a file name")));
            }
            // Presence decides, a null value included (umst-adk `worklist_snapshot.rs` `is_live`,
            // `worklist_apply.rs` `is_superseded`).
            rows.push(FiledRow { id: id.to_string(), closure: RowClosure::of(cell) });
        }
    }
    Ok(rows)
}

/// The status a cell's file in `dir` records: `None` when `dir` holds no file for the cell.
fn status_in(dir: &Path, id: &str) -> Result<Option<(String, String)>, AbsentCellRefusal> {
    let path = dir.join(format!("{id}.json"));
    let shown = path.display().to_string();
    let text = match std::fs::read_to_string(&path) {
        Ok(t) => t,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => {
            return Err(AbsentCellRefusal::CellStatusUnreadable {
                cell: id.to_string(),
                path: shown,
                detail: e.to_string(),
            })
        }
    };
    let malformed = |detail: String| AbsentCellRefusal::CellStatusMalformed {
        cell: id.to_string(),
        path: shown.clone(),
        detail,
    };
    let doc: Value = serde_json::from_str(&text).map_err(|e| malformed(format!("not JSON: {e}")))?;
    let status = doc
        .get("status")
        .and_then(Value::as_str)
        .ok_or_else(|| malformed("no string status".to_string()))?;
    Ok(Some((shown, status.to_string())))
}

/// The cells `worklist` files, each judged open or closed: by its worklist row first, then by its status files under
/// `status_dirs` (searched all; see the module documentation).
///
/// # Errors
///
/// [`AbsentCellRefusal::WorklistMalformed`] when the worklist has no `items` array or a cell no string id,
/// [`AbsentCellRefusal::CellStatusDirUnreadable`] when a status directory is not a directory,
/// [`AbsentCellRefusal::CellStatusUnreadable`] or [`AbsentCellRefusal::CellStatusMalformed`] when a status file of a
/// cell whose row is live exists and does not read, is not JSON or has no string `status`, and
/// [`AbsentCellRefusal::CellStatusConflict`] when two directories hold its file with different statuses.
pub fn filed_cells(worklist: &Value, status_dirs: &[PathBuf]) -> Result<FiledCells, AbsentCellRefusal> {
    let rows = filed_rows(worklist)?;
    if let Some(dir) = status_dirs.iter().find(|d| !d.is_dir()) {
        return Err(AbsentCellRefusal::CellStatusDirUnreadable {
            path: dir.display().to_string(),
            detail: "not a directory".to_string(),
        });
    }
    let mut filed = FiledCells::default();
    for FiledRow { id, closure } in rows {
        if let Some(closure) = closure {
            filed.closed.insert(id, closure.as_str().to_string());
            continue;
        }
        let mut readings = Vec::new();
        for dir in status_dirs {
            readings.extend(status_in(dir, &id)?);
        }
        let Some((_, status)) = readings.first().cloned() else {
            filed.open.insert(id);
            continue;
        };
        if readings.iter().any(|(_, s)| *s != status) {
            return Err(AbsentCellRefusal::CellStatusConflict { cell: id, readings });
        }
        if closes(&status) {
            filed.closed.insert(id, status);
        } else {
            filed.open.insert(id);
        }
    }
    Ok(filed)
}

/// The judgement of row `row`'s absent consumer naming `cell`: clean when the cell is filed and open.
///
/// # Errors
///
/// [`AbsentConsumerFault::ConsumerCellAbsent`] when the cell is not filed, and
/// [`AbsentConsumerFault::ConsumerRowListedUnwired`] when it is filed and closed.
pub fn judge(row: &str, cell: &str, filed: &FiledCells) -> Result<(), AbsentConsumerFault> {
    if filed.open.contains(cell) {
        return Ok(());
    }
    match filed.closed.get(cell) {
        Some(status) => Err(AbsentConsumerFault::ConsumerRowListedUnwired {
            row: row.to_string(),
            cell: cell.to_string(),
            status: status.clone(),
        }),
        None => Err(AbsentConsumerFault::ConsumerCellAbsent { row: row.to_string(), cell: cell.to_string() }),
    }
}
