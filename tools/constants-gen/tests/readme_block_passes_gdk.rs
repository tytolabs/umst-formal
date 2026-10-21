// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! The generated constants block of the README passes the house style of the document gate (GDK): the items that tie a
//! constant to the second law open with the symbol in a code span, whatever its case, so the list is of one form and one
//! capitalisation and a regeneration never reintroduces a list that mixes lower-case and capitalised openings. The gate
//! judges the hand-written lines of the README in the cell that edits them.

use constants_gen::{readme_table, Repo, Table};
use serde_json::{json, Value};
use std::path::{Path, PathBuf};

fn root() -> PathBuf {
    match std::env::var("UMST_FORMAL_ROOT") {
        Ok(r) => PathBuf::from(r),
        Err(_) => Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."),
    }
}

fn read(rel: &str) -> String {
    std::fs::read_to_string(root().join(rel)).unwrap_or_else(|e| panic!("{rel} is committed: {e}"))
}

fn block_of(table: &Value) -> String {
    let t = Table::parse(&serde_json::to_string(table).expect("serialises")).expect("a table");
    let repo = Repo::from_lakefile(&read("Lean/lakefile.lean")).expect("a repository");
    readme_table(&t, &repo).expect("a block")
}

/// The items of the list that follows the heading of the second-law ties.
fn second_law_items(block: &str) -> Vec<String> {
    block
        .lines()
        .skip_while(|l| *l != "Where these constants enter the second law:")
        .skip(2)
        .take_while(|l| l.starts_with("- "))
        .map(String::from)
        .collect()
}

#[test]
fn every_second_law_item_opens_with_its_symbol_in_a_code_span() {
    let table: Value = serde_json::from_str(&read("constants/constants.json")).expect("JSON");
    let items = second_law_items(&block_of(&table));
    let symbols = ["k_B", "R", "c²"];
    assert_eq!(items.len(), symbols.len(), "{items:?}");
    for (item, symbol) in items.iter().zip(symbols) {
        assert!(
            item.starts_with(&format!("- `{symbol}`: ")),
            "the item of {symbol} opens with a code span: {item}"
        );
    }
}

#[test]
fn a_symbol_of_either_case_is_wrapped_so_the_list_stays_of_one_form() {
    let mut table: Value = serde_json::from_str(&read("constants/constants.json")).expect("JSON");
    let rows = table["constants"].as_array_mut().expect("constants");
    let template = rows
        .iter()
        .find(|r| r["id"] == "boltzmann")
        .expect("the Boltzmann row")
        .clone();
    for (id, symbol) in [("plantedlower", "m_x"), ("plantedupper", "Zeta_x")] {
        let mut row = template.clone();
        row["id"] = json!(id);
        row["symbol"] = json!(symbol);
        row["second_law"] = json!("a planted tie to the second law");
        rows.push(row);
    }
    let items = second_law_items(&block_of(&table));
    assert_eq!(items.len(), 5, "{items:?}");
    assert!(
        items.iter().all(|i| i.starts_with("- `")),
        "no item opens with a bare symbol: {items:?}"
    );
    assert!(items.contains(&"- `m_x`: a planted tie to the second law.".to_string()));
    assert!(items.contains(&"- `Zeta_x`: a planted tie to the second law.".to_string()));
}
