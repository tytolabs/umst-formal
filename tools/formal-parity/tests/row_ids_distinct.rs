// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! Every formal_parity.json row carries its own id: the row check refuses a repeated id (RowIdDuplicate) when the row
//! is written, since every reader that indexes rows by id keeps one of them and drops the others.

use formal_parity::consumer::{row_faults, RowFault, RowInput};
use serde_json::json;

fn row(id: &str, lean: &str) -> serde_json::Value {
    json!({"id": id, "statement": "s", "lean": {"name": lean, "file": "Lean/W.lean"},
           "consumer": {"absent": {"cell": "C"}}})
}

fn faults(doc: &serde_json::Value) -> Vec<RowFault> {
    let read = |rel: &str| Err(format!("{rel} absent"));
    row_faults(&RowInput {
        repo: "umst-formal",
        doc,
        unwired: None,
        base_unwired: None,
        twin_debt: None,
        base_twin_debt: None,
        tables: &[],
        read: &read,
    })
    .expect("the document has statements")
    .faults
}

#[test]
fn a_repeated_row_id_is_refused_and_distinct_ids_are_not() {
    let repeated = json!({"statements": [
        row("web.web_kleisli_compose_well_typed", "UMST.Web.webKleisliComposeWellTyped"),
        row("web.web_kleisli_compose_well_typed", "UMST.Web.web_kleisliComposeWellTyped")]});
    assert!(faults(&repeated).contains(&RowFault::RowIdDuplicate {
        id: "web.web_kleisli_compose_well_typed".to_string(),
        count: 2
    }));
    let distinct = json!({"statements": [
        row("web.web_kleisli_compose_well_typed", "UMST.Web.webKleisliComposeWellTyped"),
        row("web.web_kleisli_compose_well_typed_graded", "UMST.Web.web_kleisliComposeWellTyped")]});
    assert!(!faults(&distinct).iter().any(|f| matches!(f, RowFault::RowIdDuplicate { .. })));
}

#[test]
fn the_committed_parity_documents_carry_distinct_ids() {
    let root = formal_parity::formal_root();
    for doc in [root.join("formal_parity.json"), root.join("../umst-formal-double-slit/formal_parity.json")] {
        let Ok(text) = std::fs::read_to_string(&doc) else { continue };
        let value: serde_json::Value = serde_json::from_str(&text).expect("the parity document is JSON");
        let dup: Vec<String> = faults(&value)
            .into_iter()
            .filter(|f| matches!(f, RowFault::RowIdDuplicate { .. }))
            .map(|f| f.to_string())
            .collect();
        assert!(dup.is_empty(), "{}: {dup:?}", doc.display());
    }
}
