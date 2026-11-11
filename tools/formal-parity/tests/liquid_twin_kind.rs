// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! A Haskell twin with a LiquidHaskell refinement signature carries its Lean statement only when the liquid ledger
//! records its file as checked SAFE at the digest of its present text; the liquid step reads the component, the
//! verdicts and the ledger with typed refusals.

use formal_parity::coverage::{
    parse_liquid_ledger, text_digest, twin_kind, twin_kind_in, DeclKind, LiquidLedger, TwinKind,
    LIQUID_SCHEMA,
};
use formal_parity::liquid::{
    failure_tail, find_on_path, ledger_entries, liquid_component, liquid_component_dist_dir,
    all_safe, module_verdicts, package_name, pinned_compiler, stale_entries, verdict_report, LiquidComponent, LiquidRefusal,
};
use std::collections::BTreeMap;

const FILE: &str = "Haskell/UMST/T.hs";

const REFINED: &str = "module UMST.T where\n\n{-@ floor_t :: t:Int -> { t >= t } @-}\nfloor_t :: Int -> ()\nfloor_t _ = ()\n\nprop_floor :: Int -> Bool\nprop_floor t = t >= t\n";

fn ledger_of(text: &str) -> LiquidLedger {
    LiquidLedger {
        checked: [(FILE.to_string(), text_digest(text))]
            .into_iter()
            .collect(),
    }
}

#[test]
fn a_refinement_twin_carries_only_at_the_checked_digest() {
    let checked = twin_kind_in("haskell", "floor_t", FILE, REFINED, &ledger_of(REFINED))
        .expect("the scanner compiles");
    assert_eq!(checked, Some(TwinKind::LiquidChecked));
    assert!(TwinKind::LiquidChecked.carries(DeclKind::Theorem));

    // One character changed after the check: the ledger no longer vouches for the text.
    let edited = REFINED.replace("t >= t", "t > t");
    let stale = twin_kind_in("haskell", "floor_t", FILE, &edited, &ledger_of(REFINED))
        .expect("the scanner compiles");
    assert_eq!(stale, Some(TwinKind::LiquidUnchecked));
    assert!(!TwinKind::LiquidUnchecked.carries(DeclKind::Theorem));

    // The ledger-free reader never counts a refinement twin as checked, and another file's entry does not vouch.
    assert_eq!(
        twin_kind("haskell", "floor_t", REFINED).expect("compiles"),
        Some(TwinKind::LiquidUnchecked)
    );
    let other = twin_kind_in(
        "haskell",
        "floor_t",
        "Haskell/UMST/U.hs",
        REFINED,
        &ledger_of(REFINED),
    )
    .expect("compiles");
    assert_eq!(other, Some(TwinKind::LiquidUnchecked));
}

#[test]
fn a_property_stays_a_property_and_a_trusted_file_is_axiom_backed() {
    let prop = twin_kind_in("haskell", "prop_floor", FILE, REFINED, &ledger_of(REFINED))
        .expect("compiles");
    assert_eq!(prop, Some(TwinKind::Property));

    let assumed =
        format!("{REFINED}\n{{-@ assume helper :: {{ false }} @-}}\nhelper :: ()\nhelper = ()\n");
    let kind =
        twin_kind_in("haskell", "floor_t", FILE, &assumed, &ledger_of(&assumed)).expect("compiles");
    assert_eq!(
        kind,
        Some(TwinKind::AxiomBacked {
            axioms: vec!["assume".to_string()]
        })
    );

    let skipped = format!("{{-@ LIQUID \"--skip-module\" @-}}\n{REFINED}");
    let kind =
        twin_kind_in("haskell", "floor_t", FILE, &skipped, &ledger_of(&skipped)).expect("compiles");
    assert_eq!(
        kind,
        Some(TwinKind::AxiomBacked {
            axioms: vec!["skip-module".to_string()]
        })
    );
}

#[test]
fn the_ledger_holds_safe_files_only() {
    let doc = serde_json::json!({"schema": LIQUID_SCHEMA, "entries": [
        {"file": FILE, "module": "UMST.T", "sha256": text_digest(REFINED), "result": "UNSAFE"}]});
    assert!(parse_liquid_ledger(&doc).is_err());
    let doc = serde_json::json!({"schema": LIQUID_SCHEMA, "entries": [
        {"file": FILE, "module": "UMST.T", "sha256": text_digest(REFINED), "result": "SAFE"}]});
    assert_eq!(
        parse_liquid_ledger(&doc).expect("a SAFE ledger parses"),
        ledger_of(REFINED)
    );
}

const CABAL: &str = "cabal-version: 3.0\nname: x\n\nlibrary\n  exposed-modules:\n    UMST.Main\n\nlibrary liquid-twins\n  exposed-modules:\n    UMST.Web\n    UMST.Web.WebMat\n  hs-source-dirs:   .\n  build-depends:\n    base\n  if !flag(liquid)\n    buildable: False\n";

#[test]
fn the_component_is_read_by_indentation() {
    let c = liquid_component("x.cabal", CABAL).expect("the stanza is read");
    assert_eq!(
        c.modules,
        vec!["UMST.Web".to_string(), "UMST.Web.WebMat".to_string()]
    );
    assert_eq!(c.source_dirs, vec![".".to_string()]);
    assert!(matches!(
        liquid_component("x.cabal", "library\n  exposed-modules: A\n"),
        Err(LiquidRefusal::ComponentAbsent { .. })
    ));
    assert_eq!(
        pinned_compiler("-- with-compiler: ghc-9.4\nwith-compiler: ghc-9.10.1\n").expect("pinned"),
        "ghc-9.10.1"
    );
    assert_eq!(
        pinned_compiler("packages: .\n"),
        Err(LiquidRefusal::CompilerUnpinned)
    );
}

/// The output of the real build: LiquidHaskell's colour reset opens the second module's line.
const BUILD: &str = "[1 of 2] Compiling UMST.Web         ( UMST/Web.hs, o )\n\x1b[1;92m\n**** LIQUID: SAFE (98 constraints checked) ****\n\x1b[0m[2 of 2] Compiling UMST.Web.WebMat  ( UMST/Web/WebMat.hs, o )\n\x1b[1;91m\n**** LIQUID: UNSAFE ****\n\x1b[0m";

#[test]
fn every_module_needs_a_safe_verdict() {
    let verdicts = module_verdicts(BUILD).expect("the patterns compile");
    assert_eq!(verdicts.get("UMST.Web").map(String::as_str), Some("SAFE"));
    assert_eq!(
        verdicts.get("UMST.Web.WebMat").map(String::as_str),
        Some("UNSAFE")
    );
    let component = LiquidComponent {
        source_dirs: vec![".".to_string()],
        modules: vec!["UMST.Web".to_string(), "UMST.Web.WebMat".to_string()],
    };
    let files: BTreeMap<String, (String, String)> = component
        .modules
        .iter()
        .map(|m| (m.clone(), (format!("Haskell/{m}.hs"), REFINED.to_string())))
        .collect();
    assert_eq!(
        ledger_entries(&component, &verdicts, &files),
        Err(LiquidRefusal::ModuleNotSafe {
            module: "UMST.Web.WebMat".to_string(),
            verdict: "UNSAFE".to_string()
        })
    );
    let safe = module_verdicts(&BUILD.replace("UNSAFE", "SAFE")).expect("compiles");
    let entries = ledger_entries(&component, &safe, &files).expect("both modules are SAFE");
    assert_eq!(entries.len(), 2);

    // The committed ledger agrees with the fresh check, and a changed digest is named stale.
    let ledger = LiquidLedger {
        checked: entries
            .iter()
            .map(|e| (e.file.clone(), e.sha256.clone()))
            .collect(),
    };
    assert!(stale_entries(&ledger, &entries).is_empty());
    let mut moved = ledger.clone();
    moved
        .checked
        .insert("Haskell/UMST.Web.hs".to_string(), text_digest("changed"));
    assert_eq!(
        stale_entries(&moved, &entries),
        vec!["Haskell/UMST.Web.hs".to_string()]
    );
}

#[test]
fn an_absent_tool_and_an_empty_check_are_refused() {
    let path = std::ffi::OsString::from("/opt/a:/opt/b");
    let only_b_cabal = |p: &std::path::Path| p == std::path::Path::new("/opt/b/cabal");
    assert_eq!(
        find_on_path("cabal", Some(&path), &only_b_cabal).expect("cabal is in /opt/b"),
        std::path::PathBuf::from("/opt/b/cabal")
    );
    assert_eq!(
        find_on_path("ghc-9.10.1", Some(&path), &only_b_cabal),
        Err(LiquidRefusal::ToolAbsent {
            program: "ghc-9.10.1".to_string(),
            searched: 2
        })
    );
    assert_eq!(
        find_on_path("z3", None, &only_b_cabal),
        Err(LiquidRefusal::ToolAbsent {
            program: "z3".to_string(),
            searched: 0
        })
    );
    let empty = LiquidComponent {
        source_dirs: vec![".".to_string()],
        modules: vec![],
    };
    assert_eq!(
        ledger_entries(&empty, &BTreeMap::new(), &BTreeMap::new()),
        Err(LiquidRefusal::NoModuleChecked)
    );
    // Trailing blank lines (colour resets) do not hide the error line of a failed build.
    assert_eq!(failure_tail("error: X\n\x1b[0m\n\n   \n", 1), "error: X");
    assert_eq!(failure_tail("Compiling A\nerror: X\n\n\n", 1), "error: X");
}

#[test]
fn the_component_build_directory_is_read_from_the_plan() {
    assert_eq!(
        package_name("cabal-version: 3.0\nname:            umst-formal\n"),
        Some("umst-formal".to_string())
    );
    assert_eq!(package_name("cabal-version: 3.0\n"), None);
    let plan = serde_json::json!({"install-plan": [
        {"pkg-name": "base", "style": "global", "component-name": "lib"},
        {"pkg-name": "umst-formal", "style": "local", "component-name": "test:web-props", "dist-dir": "/b/t/web-props"},
        {"pkg-name": "umst-formal", "style": "local", "component-name": "lib", "dist-dir": "/b/umst-formal-0.1.0.0"}]});
    assert_eq!(
        liquid_component_dist_dir(&plan, "umst-formal"),
        Some(std::path::PathBuf::from(
            "/b/umst-formal-0.1.0.0/l/liquid-twins"
        ))
    );
    assert_eq!(
        liquid_component_dist_dir(&plan, "umst-formal-double-slit"),
        None
    );
}

#[test]
fn a_read_only_check_prints_each_verdict_beside_the_staleness_note() {
    let component = LiquidComponent {
        source_dirs: vec![".".to_string()],
        modules: vec!["UMST.A".to_string(), "UMST.B".to_string()],
    };
    let build = "[1 of 2] Compiling UMST.A ( A.hs )\nLIQUID: SAFE\n[2 of 2] Compiling UMST.B ( B.hs )\nLIQUID: UNSAFE\n\
                 Building done\nUMST/B.hs:9:3: error:\n    Liquid Type Mismatch\n    massDensityQ old new <=> d <= 101\n\nError: cabal: Failed\n";
    let verdicts = module_verdicts(build).expect("verdict patterns compile");
    let stale = vec!["Haskell/UMST/A.hs".to_string()];
    let report = verdict_report(&component, &verdicts, build, &stale);
    assert!(report.contains("SAFE UMST.A\n"), "{report}");
    assert!(report.contains("UNSAFE UMST.B\n"), "{report}");
    assert!(report.contains("Liquid Type Mismatch"), "the failing refinement is printed: {report}");
    assert!(report.contains("note: LiquidLedgerStale") && report.contains("Haskell/UMST/A.hs"), "{report}");
    assert!(!all_safe(&component, &verdicts));
    let safe = module_verdicts("[1 of 1] Compiling UMST.A ( A.hs )\nLIQUID: SAFE\n").expect("patterns");
    let one = LiquidComponent { source_dirs: vec![".".to_string()], modules: vec!["UMST.A".to_string()] };
    let only = verdict_report(&one, &safe, "", &stale);
    assert!(only.starts_with("SAFE UMST.A\n") && only.contains("note: LiquidLedgerStale"), "the verdict stands beside the note: {only}");
    assert!(all_safe(&one, &safe));
}
