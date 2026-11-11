// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! Each parity row names its consumer, each language entry its twin kind, and a law table's rows name its entries:
//! a row added with no consumer, a malformed consumer, a grown unwired or twin-debt list, a consumer row listed as
//! unwired, a stale twin kind and a law-table entry its row does not name are each refused.

use formal_parity::consumer::{
    law_table_entries, resolve_consumers, row_faults, Consumer, CrateSources, LawTable, RowFault, RowInput,
};
use formal_parity::coverage::{twin_kind, TwinKind};
use formal_parity::{formal_root, run};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

const LEAN: &str = "theorem law_a : True := trivial\ntheorem law_b : True := trivial\n";
const COQ: &str = "Theorem law_a : True.\nProof. exact I. Qed.\nTheorem law_b : True.\nProof. exact I. Qed.\n";
const COQ_AXIOM: &str =
    "Axiom ax : True.\nTheorem law_a : True.\nProof. exact ax. Qed.\nTheorem law_b : True.\nProof. exact I. Qed.\n";
const AGDA: &str = "module L where\nopen import Agda.Builtin.Unit\n\nlaw-a : ⊤\nlaw-a = tt\n\nlaw-b : ⊤\nlaw-b = tt\n";
const HASKELL: &str = "module L where\nimport Data.Type.Equality\n\nlaw_a :: Int :~: Int\nlaw_a = Refl\n\nlaw_b :: Int :~: Int\nlaw_b = Refl\n";

const TABLE: &str = r#"
pub const FIXTURE_LAWS: [FormalLaw; 2] = [
    law("umst-formal", "laws.a", "UMST.law_a"),
    law("umst-formal-double-slit", "elsewhere.c", "UMST.law_c"),
];
"#;

fn files() -> BTreeMap<&'static str, &'static str> {
    BTreeMap::from([
        ("Lean/L.lean", LEAN),
        ("Coq/L.v", COQ),
        ("Agda/L.agda", AGDA),
        ("Haskell/L.hs", HASKELL),
    ])
}

fn row(id: &str, short: &str, consumer: Option<Value>) -> Value {
    let agda = short.replace('_', "-");
    let mut r = json!({
        "id": id, "statement": "True",
        "lean": {"name": format!("UMST.{short}"), "file": "Lean/L.lean", "twin_kind": "Proved"},
        "coq": {"name": short, "file": "Coq/L.v", "twin_kind": "Proved"},
        "agda": {"name": format!("L.{agda}"), "file": "Agda/L.agda", "twin_kind": "Proved"},
        "haskell": {"name": short, "file": "Haskell/L.hs", "twin_kind": "Proved"}
    });
    if let Some(c) = consumer {
        r["consumer"] = c;
    }
    r
}

fn table_consumer(id: &str) -> Value {
    json!({"crate": "fixture-kernel", "item": "laws::FIXTURE_LAWS", "key": id})
}

fn table() -> LawTable {
    LawTable {
        krate: "fixture-kernel".to_string(),
        item: "laws::FIXTURE_LAWS".to_string(),
        entries: law_table_entries(TABLE, "laws::FIXTURE_LAWS").expect("the fixture table has entries"),
    }
}

fn set(ids: &[&str]) -> BTreeSet<String> {
    ids.iter().map(|s| (*s).to_string()).collect()
}

struct Case {
    rows: Vec<Value>,
    unwired: Option<BTreeSet<String>>,
    base_unwired: Option<BTreeSet<String>>,
    twin_debt: Option<BTreeSet<String>>,
    base_twin_debt: Option<BTreeSet<String>>,
    sources: BTreeMap<&'static str, &'static str>,
}

impl Case {
    /// The base: law_a is the table's row and names its entry; law_b is unwired at the base.
    fn base() -> Self {
        Self {
            rows: vec![
                row("laws.a", "law_a", Some(table_consumer("laws.a"))),
                row("laws.b", "law_b", None),
            ],
            unwired: Some(set(&["laws.b"])),
            base_unwired: Some(set(&["laws.b"])),
            twin_debt: Some(BTreeSet::new()),
            base_twin_debt: Some(BTreeSet::new()),
            sources: files(),
        }
    }

    fn faults(&self) -> Vec<RowFault> {
        let doc = json!({"statements": self.rows});
        let sources = self.sources.clone();
        let read = move |rel: &str| {
            sources
                .get(rel)
                .map(|s| (*s).to_string())
                .ok_or_else(|| format!("{rel} absent"))
        };
        row_faults(&RowInput {
            repo: "umst-formal",
            doc: &doc,
            unwired: self.unwired.as_ref(),
            base_unwired: self.base_unwired.as_ref(),
            twin_debt: self.twin_debt.as_ref(),
            base_twin_debt: self.base_twin_debt.as_ref(),
            tables: &[table()],
            read: &read,
        })
        .expect("the fixture document has statements")
        .faults
    }
}

#[test]
fn the_base_passes_with_a_table_row_naming_its_entry() {
    assert_eq!(Case::base().faults(), vec![]);
}

#[test]
fn an_added_row_without_a_consumer_is_refused() {
    let mut c = Case::base();
    c.rows.push(row("laws.added", "law_b", None));
    assert_eq!(
        c.faults(),
        vec![RowFault::RowWithoutConsumer {
            id: "laws.added".to_string()
        }]
    );
}

#[test]
fn an_absent_consumer_naming_its_cell_passes() {
    let mut c = Case::base();
    c.rows.push(row(
        "laws.added",
        "law_b",
        Some(json!({"absent": {"cell": "FIXTURE-WIRING"}})),
    ));
    assert_eq!(c.faults(), vec![]);
    assert_eq!(
        Consumer::parse(&json!({"absent": {"cell": "FIXTURE-WIRING"}})),
        Ok(Consumer::Absent {
            cell: "FIXTURE-WIRING".to_string()
        })
    );
}

#[test]
fn a_consumer_naming_neither_an_item_nor_a_cell_is_malformed() {
    let mut c = Case::base();
    c.rows
        .push(row("laws.added", "law_b", Some(json!({"note": "wired somewhere"}))));
    assert!(
        matches!(c.faults().as_slice(), [RowFault::ConsumerMalformed { id, .. }] if id == "laws.added"),
        "{:?}",
        c.faults()
    );
}

#[test]
fn a_row_appended_to_the_unwired_list_is_refused() {
    let mut c = Case::base();
    c.rows.push(row("laws.added", "law_b", None));
    c.unwired = Some(set(&["laws.b", "laws.added"]));
    assert_eq!(
        c.faults(),
        vec![RowFault::UnwiredDebtGrew {
            id: "laws.added".to_string()
        }]
    );
}

#[test]
fn a_law_table_row_moved_into_the_unwired_list_is_refused() {
    let mut c = Case::base();
    c.unwired = Some(set(&["laws.b", "laws.a"]));
    let faults = c.faults();
    assert!(
        faults.contains(&RowFault::ConsumerRowListedUnwired {
            id: "laws.a".to_string()
        }),
        "{faults:?}"
    );
    assert!(
        faults.contains(&RowFault::UnwiredDebtGrew {
            id: "laws.a".to_string()
        }),
        "{faults:?}"
    );
}

#[test]
fn a_table_entry_whose_row_does_not_name_it_is_refused() {
    let mut c = Case::base();
    c.rows[0] = row(
        "laws.a",
        "law_a",
        Some(json!({"crate": "fixture-kernel", "item": "other::ITEM"})),
    );
    assert_eq!(
        c.faults(),
        vec![RowFault::TableEntryUnnamed {
            id: "laws.a".to_string(),
            table: "fixture-kernel::laws::FIXTURE_LAWS".to_string()
        }]
    );
}

#[test]
fn a_table_row_naming_another_entrys_key_is_refused() {
    let mut c = Case::base();
    c.rows[0] = row("laws.a", "law_a", Some(table_consumer("elsewhere.c")));
    assert_eq!(
        c.faults(),
        vec![
            RowFault::TableEntryUnnamed {
                id: "laws.a".to_string(),
                table: "fixture-kernel::laws::FIXTURE_LAWS".to_string()
            },
            RowFault::ConsumerNamesNoTableEntry {
                id: "laws.a".to_string(),
                table: "fixture-kernel::laws::FIXTURE_LAWS".to_string()
            }
        ]
    );
}

#[test]
fn a_consumer_naming_the_table_without_an_entry_is_refused() {
    let mut c = Case::base();
    c.rows[1] = row("laws.b", "law_b", Some(table_consumer("laws.b")));
    c.unwired = Some(BTreeSet::new());
    assert_eq!(
        c.faults(),
        vec![RowFault::ConsumerNamesNoTableEntry {
            id: "laws.b".to_string(),
            table: "fixture-kernel::laws::FIXTURE_LAWS".to_string()
        }]
    );
}

#[test]
fn a_coq_twin_on_an_axiom_is_axiom_backed_and_its_row_is_twin_debt() {
    assert_eq!(
        twin_kind("coq", "law_a", COQ_AXIOM).expect("the scanner compiles"),
        Some(TwinKind::AxiomBacked {
            axioms: vec!["ax".to_string()]
        })
    );
    let mut c = Case::base();
    c.sources.insert("Coq/L.v", COQ_AXIOM);
    let faults = c.faults();
    assert!(
        faults
            .iter()
            .any(|f| matches!(f, RowFault::TwinKindStale { id, language: "coq", .. } if id == "laws.a")),
        "the written kind is stale: {faults:?}"
    );
    assert!(
        faults
            .iter()
            .any(|f| matches!(f, RowFault::RowTwinsShort { id, .. } if id == "laws.a")),
        "the row is not twin debt yet: {faults:?}"
    );
    c.rows[0]["coq"]["twin_kind"] = json!({"AxiomBacked": ["ax"]});
    c.twin_debt = Some(set(&["laws.a"]));
    assert_eq!(
        c.faults(),
        vec![RowFault::TwinDebtGrew {
            id: "laws.a".to_string()
        }]
    );
    c.base_twin_debt = Some(set(&["laws.a"]));
    assert_eq!(c.faults(), vec![]);
}

#[test]
fn a_quickcheck_property_twin_makes_its_row_twin_debt() {
    let mut c = Case::base();
    c.rows[0]["haskell"] = json!({"name": "prop_law_a", "file": "Haskell/P.hs", "twin_kind": "Property"});
    c.sources
        .insert("Haskell/P.hs", "prop_law_a :: Int -> Bool\nprop_law_a n = n == n\n");
    let faults = c.faults();
    assert!(
        faults
            .iter()
            .any(|f| matches!(f, RowFault::RowTwinsShort { id, .. } if id == "laws.a")),
        "{faults:?}"
    );
}

#[test]
fn the_law_table_reader_takes_each_entry() {
    let entries = law_table_entries(TABLE, "laws::FIXTURE_LAWS").expect("the fixture table has entries");
    assert_eq!(
        entries,
        BTreeSet::from([
            ("umst-formal".to_string(), "laws.a".to_string()),
            ("umst-formal-double-slit".to_string(), "elsewhere.c".to_string())
        ])
    );
    assert!(law_table_entries(TABLE, "OTHER").is_err());
}

#[test]
fn both_formal_repositories_hold_their_row_lists() {
    let formal = formal_root();
    let siblings = formal.parent().expect("umst-formal has a parent");
    for repo in [formal.clone(), siblings.join("umst-formal-double-slit")] {
        let args: Vec<String> = ["coverage", "--root"]
            .iter()
            .map(|s| (*s).to_string())
            .chain([repo.display().to_string()])
            .collect();
        let out = run(&args, Path::new("/"));
        assert_eq!(out.code, 0, "{}: {}{}", repo.display(), out.stdout, out.stderr);
        assert!(
            out.stdout.contains("parity rows: ") && out.stdout.contains("refused 0"),
            "{}",
            out.stdout
        );
    }
}

/// The fixture kernel crate's sources: the law table and one public constant.
fn kernel_sources() -> CrateSources {
    vec![
        ("src/laws.rs".to_string(), TABLE.to_string()),
        (
            "src/lib.rs".to_string(),
            "pub mod laws;\npub const LAW_B_BOUND: u8 = 1;\nconst PRIVATE_BOUND: u8 = 2;\n".to_string(),
        ),
    ]
}

fn resolve(rows: Vec<Value>) -> (Vec<RowFault>, Vec<LawTable>) {
    let doc = json!({ "statements": rows });
    let sources_of = |krate: &str| (krate == "fixture-kernel").then(kernel_sources);
    resolve_consumers(&doc, &sources_of).expect("the fixture document has statements")
}

#[test]
fn a_consumer_naming_a_gone_item_or_crate_is_refused() {
    let named = |item: &str| Some(json!({"crate": "fixture-kernel", "item": item}));
    let (faults, _) = resolve(vec![
        row("laws.b", "law_b", named("LAW_B_BOUND")),
        row("laws.gone", "law_b", named("GONE_BOUND")),
        row("laws.private", "law_b", named("PRIVATE_BOUND")),
        row("laws.crate", "law_b", Some(json!({"crate": "gone-crate", "item": "X"}))),
    ]);
    assert_eq!(
        faults,
        vec![
            RowFault::ConsumerItemAbsent {
                id: "laws.gone".to_string(),
                krate: "fixture-kernel".to_string(),
                item: "GONE_BOUND".to_string()
            },
            RowFault::ConsumerItemAbsent {
                id: "laws.private".to_string(),
                krate: "fixture-kernel".to_string(),
                item: "PRIVATE_BOUND".to_string()
            },
            RowFault::ConsumerCrateAbsent {
                id: "laws.crate".to_string(),
                krate: "gone-crate".to_string()
            },
        ]
    );
}

#[test]
fn the_law_table_is_read_by_default_and_a_gone_key_is_refused() {
    let (faults, tables) = resolve(vec![row("laws.a", "law_a", Some(table_consumer("laws.a")))]);
    assert_eq!(faults, vec![]);
    assert_eq!(
        tables,
        vec![table()],
        "the table a keyed consumer names is read from its crate"
    );
    let mut c = Case::base();
    c.rows[0] = row("laws.a", "law_a", Some(table_consumer("laws.gone")));
    assert!(
        c.faults().contains(&RowFault::ConsumerNamesNoTableEntry {
            id: "laws.a".to_string(),
            table: "fixture-kernel::laws::FIXTURE_LAWS".to_string()
        }),
        "{:?}",
        c.faults()
    );
}

/// A fixture workspace: `umst.toml` and a git toplevel, a kernel crate under `umst/`, and a formal repository whose one row names a
/// consumer item of the kernel; the coverage command runs with no flag.
fn fixture_workspace(tag: &str, item: &str) -> std::path::PathBuf {
    let ws = std::env::temp_dir().join(format!("row-consumer-{tag}-{}", std::process::id()));
    let put = |rel: &str, text: &str| {
        let p = ws.join(rel);
        std::fs::create_dir_all(p.parent().expect("a fixture path has a parent")).expect("fixture directory");
        std::fs::write(p, text).expect("fixture file");
    };
    put("umst.toml", "name = \"fixture/workspace\"\n");
    put(".git/HEAD", "ref: refs/heads/main\n");
    put(
        "umst/kernel/Cargo.toml",
        "[package]\nname = \"fixture-kernel\"\nversion = \"0.0.0\"\n",
    );
    for (path, text) in kernel_sources() {
        put(&format!("umst/kernel/{path}"), &text);
    }
    let repo = "umst/umst-formal";
    put(&format!("{repo}/umst.toml"), "name = \"fixture/umst-formal\"\npath = \"umst/umst-formal\"\n");
    put(
        &format!("{repo}/Lean/lakefile.lean"),
        "@[default_target]\nlean_lib Fix where\n  roots := #[`L]\n  srcDir := \".\"\n",
    );
    for (rel, text) in files() {
        put(&format!("{repo}/{rel}"), text);
    }
    let doc = json!({"schema": "umst_formal_parity_v1", "contract_modules": [], "max_absent": 0,
        "statements": [row("laws.b", "law_b", Some(json!({"crate": "fixture-kernel", "item": item})))]});
    put(
        &format!("{repo}/formal_parity.json"),
        &serde_json::to_string_pretty(&doc).expect("JSON renders"),
    );
    put(
        &format!("{repo}/lean_only_debt.json"),
        r#"{"schema": "umst_lean_only_debt_v1", "entries": [{"file": "Lean/L.lean", "name": "law_a", "kind": "theorem"}]}"#,
    );
    ws.join(repo)
}

fn coverage(root: &std::path::Path) -> formal_parity::CommandOutput {
    let args: Vec<String> = ["coverage", "--root"]
        .iter()
        .map(|s| (*s).to_string())
        .chain([root.display().to_string()])
        .collect();
    run(&args, Path::new("/"))
}

#[test]
fn the_command_refuses_a_consumer_naming_a_gone_item_with_no_flag() {
    let good = coverage(&fixture_workspace("good", "LAW_B_BOUND"));
    assert_eq!(good.code, 0, "{}{}", good.stdout, good.stderr);
    assert!(good.stdout.contains("consumers resolved against"), "{}", good.stdout);
    let gone = coverage(&fixture_workspace("gone", "GONE_BOUND"));
    assert_eq!(gone.code, 1, "{}{}", gone.stdout, gone.stderr);
    assert!(
        gone.stderr
            .contains("ConsumerItemAbsent: laws.b names fixture-kernel::GONE_BOUND"),
        "{}",
        gone.stderr
    );
}

/// A stray marker: a scratch directory that holds `workspace/ops` and a decoy kernel crate above a copy of the formal
/// repository, the shape of a build-root TMPDIR above the preflight's temporary tree.
fn stray_tree(tag: &str) -> (std::path::PathBuf, std::path::PathBuf) {
    let ws = fixture_workspace(tag, "LAW_B_BOUND");
    let stray = std::env::temp_dir().join(format!("row-consumer-stray-{tag}-{}", std::process::id()));
    let put = |rel: &str, text: &str| {
        let p = stray.join(rel);
        std::fs::create_dir_all(p.parent().expect("a fixture path has a parent")).expect("fixture directory");
        std::fs::write(p, text).expect("fixture file");
    };
    put("workspace/ops/README", "a scratch directory with an ops marker\n");
    put("umst/kernel/Cargo.toml", "[package]\nname = \"fixture-kernel\"\nversion = \"0.0.0\"\n");
    for (path, text) in kernel_sources() {
        put(&format!("umst/kernel/{path}"), &text);
    }
    let tree = stray.join("tree");
    let copied = std::process::Command::new("cp")
        .arg("-R")
        .arg(ws.join(""))
        .arg(&tree)
        .status()
        .expect("cp runs");
    assert!(copied.success());
    (ws, tree)
}

#[test]
fn a_stray_workspace_ops_directory_above_the_tree_is_no_workspace() {
    let (ws, tree) = stray_tree("ignored");
    let out = coverage(&tree);
    assert!(
        out.stdout.contains("consumers resolved against nothing"),
        "the decoy crate of the stray marker must not be read as the workspace: {}{}",
        out.stdout,
        out.stderr
    );
    let args: Vec<String> = ["coverage", "--root", &tree.display().to_string(), "--workspace", &ws.parent().expect("parent").parent().expect("root").display().to_string()]
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    let named = run(&args, std::path::Path::new("/"));
    assert_eq!(named.code, 0, "--workspace names the workspace that resolves the consumer: {}{}", named.stdout, named.stderr);
    assert!(named.stdout.contains("consumers resolved against 1 workspace crates"), "{}", named.stdout);
}

/// A copy of the formal repository under a directory of another name, as the preflight's temporary `tree` and
/// close-guard's `git archive` layout are, with a row whose consumer is a law-table entry keyed by the repository.
fn renamed_copy(tag: &str, declared: bool) -> (std::path::PathBuf, std::path::PathBuf) {
    let repo = fixture_workspace(tag, "LAW_B_BOUND");
    let doc = json!({"schema": "umst_formal_parity_v1", "contract_modules": [], "max_absent": 0,
        "statements": [row("laws.a", "law_a", Some(table_consumer("laws.a"))),
                       row("laws.b", "law_b", Some(json!({"crate": "fixture-kernel", "item": "LAW_B_BOUND"})))]});
    std::fs::write(repo.join("formal_parity.json"), serde_json::to_string_pretty(&doc).expect("JSON renders"))
        .expect("fixture file");
    std::fs::write(repo.join("lean_only_debt.json"), r#"{"schema": "umst_lean_only_debt_v1", "entries": []}"#)
        .expect("fixture file");
    if !declared {
        std::fs::remove_file(repo.join("umst.toml")).expect("the fixture declares its identity");
    }
    let tree = std::env::temp_dir().join(format!("row-consumer-renamed-{tag}-{}", std::process::id())).join("tree");
    let _ = std::fs::remove_dir_all(&tree);
    std::fs::create_dir_all(tree.parent().expect("parent")).expect("fixture directory");
    let copied = std::process::Command::new("cp").arg("-R").arg(repo.join("")).arg(&tree).status().expect("cp runs");
    assert!(copied.success());
    let ws = repo.parent().expect("umst").parent().expect("workspace").to_path_buf();
    (ws, tree)
}

fn coverage_in(tree: &Path, ws: &Path) -> formal_parity::CommandOutput {
    let args: Vec<String> = ["coverage", "--root", &tree.display().to_string(), "--workspace", &ws.display().to_string()]
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    run(&args, Path::new("/"))
}

#[test]
fn a_law_table_entry_is_found_from_a_copy_under_any_directory_name() {
    let (ws, tree) = renamed_copy("named", true);
    let out = coverage_in(&tree, &ws);
    assert!(
        !out.stderr.contains("ConsumerNamesNoTableEntry") && out.stdout.contains("parity rows: umst-formal:"),
        "the repository is named by its umst.toml, not by the directory `tree`: {}{}",
        out.stdout,
        out.stderr
    );
}

#[test]
fn a_copy_that_declares_no_identity_is_refused_by_name() {
    let (ws, tree) = renamed_copy("undeclared", false);
    let out = coverage_in(&tree, &ws);
    assert_ne!(out.code, 0, "{}{}", out.stdout, out.stderr);
    assert!(out.stderr.contains("RepoIdentityUndeclared"), "{}{}", out.stdout, out.stderr);
}
