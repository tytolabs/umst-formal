// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0

//! Regression tests for `LIQUID-CHECK-REQUIRES-TWO-FRESH-BUILD-SAFE-RUNS`:
//! 1. `liquid-check --write` purges all `.liquid` sidecar cache dirs and `dist-newstyle/build`
//!    before Run 1 and again before Run 2, succeeding and writing `liquid_checked.json` only
//!    when both clean fresh runs report `SAFE` on every module.
//! 2. When Run 1 reports `SAFE` and Run 2 reports `UNSAFE`, `liquid-check --write` refuses
//!    with `NonReproducibleLiquidSafe` (naming the module, both verdicts, and UTC timestamp)
//!    and leaves `liquid_checked.json` untouched.
//! 3. `liquid_component_dist_dir` matches both sub-library (`lib:liquid-twins`) and main
//!    library (`lib`) `plan.json` layouts, and `require_two_fresh_safe_runs` catches every
//!    disagreement (`SAFE` vs `UNSAFE`, `SAFE` vs `absent`).

use formal_parity::liquid::{
    liquid_component_dist_dir, require_two_fresh_safe_runs, LiquidComponent, LiquidRefusal,
};
use serde_json::json;
use std::collections::BTreeMap;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;

fn write_file(path: &Path, text: &str) {
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent).expect("create parent dir");
    }
    std::fs::write(path, text).expect("write fixture file");
}

fn write_exec(path: &Path, script: &str) {
    write_file(path, script);
    let mut perms = std::fs::metadata(path).expect("metadata").permissions();
    perms.set_mode(0o755);
    std::fs::set_permissions(path, perms).expect("chmod +x");
}

fn make_fixture_repo(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "formal-parity-two-fresh-{tag}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create repo dir");
    write_file(&dir.join("umst.toml"), "path = \"umst/umst-formal-fresh-fixture\"\n");
    write_file(
        &dir.join("Haskell/cabal.project"),
        "packages: .\nwith-compiler: ghc-9.10.1\n",
    );
    write_file(
        &dir.join("Haskell/umst-formal.cabal"),
        "cabal-version: 2.2\nname: umst-formal\nversion: 0.1.0.0\n\nlibrary liquid-twins\n  exposed-modules:\n    FixtureTwin\n  hs-source-dirs: .\n",
    );
    write_file(
        &dir.join("Haskell/FixtureTwin.hs"),
        "module FixtureTwin where\n",
    );
    dir
}

fn plan_json_text(dist_dir: &Path) -> String {
    json!({
        "install-plan": [
            {
                "style": "local",
                "pkg-name": "umst-formal",
                "component-name": "lib:liquid-twins",
                "dist-dir": dist_dir.display().to_string()
            },
            { "pkg-name": "liquidhaskell", "pkg-version": "0.9.10.1.2" },
            { "pkg-name": "liquid-fixpoint", "pkg-version": "0.9.6.3.2" }
        ]
    })
    .to_string()
}

#[test]
fn write_runs_two_clean_fresh_builds_and_purges_liquid_caches_before_each() {
    let repo = make_fixture_repo("two-safe");
    let tools = repo.join("bin");
    let count_file = repo.join("run_count.txt");
    let cache_leak_marker = repo.join("cache_leaked.marker");
    let hdir = repo.join("Haskell");
    let dist_sublib = hdir.join("dist-newstyle/build/x86_64/ghc-9.10.1/umst-formal-0.1.0.0/l/liquid-twins");
    let plan_path = hdir.join("dist-newstyle/cache/plan.json");

    // Pre-seed stale `.liquid` sidecar caches and `dist-newstyle/build` artifacts before Run 1.
    write_file(&hdir.join(".liquid/stale.fq"), "stale");
    write_file(&hdir.join("UMST/.liquid/stale.bspec"), "stale");
    write_file(&dist_sublib.join("stale.o"), "stale");
    write_file(&plan_path, &plan_json_text(&dist_sublib));

    write_exec(&tools.join("z3"), "#!/bin/sh\necho 'Z3 version 5.3.2 - 64 bit'\n");
    write_exec(&tools.join("ghc-9.10.1"), "#!/bin/sh\necho '9.10.1'\n");
    write_exec(
        &tools.join("cabal"),
        &format!(
            "#!/bin/sh\n\
             if [ -d '{h}/.liquid' ] || [ -d '{h}/UMST/.liquid' ] || [ -d '{h}/dist-newstyle/build' ]; then\n\
               echo 'CACHE_NOT_PURGED' > '{leak}'\n\
               exit 99\n\
             fi\n\
             N=0\n\
             if [ -f '{cnt}' ]; then read -r N < '{cnt}'; fi\n\
             N=$((N + 1))\n\
             echo \"$N\" > '{cnt}'\n\
             /bin/mkdir -p '{h}/.liquid' '{h}/UMST/.liquid' '{dist}' '{h}/dist-newstyle/cache'\n\
             echo 'fresh' > '{h}/.liquid/run.fq'\n\
             echo 'fresh' > '{h}/UMST/.liquid/run.bspec'\n\
             echo 'obj' > '{dist}/FixtureTwin.o'\n\
             printf '%s' '{plan}' > '{plan_path}'\n\
             echo '[1 of 1] Compiling FixtureTwin ( FixtureTwin.hs, FixtureTwin.o )'\n\
             echo '**** LIQUID: SAFE (4 constraints checked) ****'\n\
             exit 0\n",
            h = hdir.display(),
            leak = cache_leak_marker.display(),
            cnt = count_file.display(),
            dist = dist_sublib.display(),
            plan = plan_json_text(&dist_sublib),
            plan_path = plan_path.display(),
        ),
    );

    let bin = env!("CARGO_BIN_EXE_formal-parity");
    let out = Command::new(bin)
        .args(["liquid-check", "--root", &repo.display().to_string(), "--write"])
        .env("PATH", &tools)
        .output()
        .expect("run formal-parity");

    assert!(
        out.status.success(),
        "two fresh SAFE runs must succeed; stdout={} stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        !cache_leak_marker.exists(),
        ".liquid and dist-newstyle/build caches must be purged before BOTH fresh runs"
    );
    assert_eq!(
        std::fs::read_to_string(&count_file)
            .expect("count file")
            .trim(),
        "2",
        "liquid-check --write must invoke cabal exactly twice (two clean fresh runs)"
    );
    assert!(
        repo.join("liquid_checked.json").is_file(),
        "liquid_checked.json must be written after two fresh SAFE runs"
    );

    let _ = std::fs::remove_dir_all(&repo);
}

#[test]
fn write_refuses_non_reproducible_safe_when_run1_safe_and_run2_unsafe() {
    let repo = make_fixture_repo("non-repro");
    let tools = repo.join("bin");
    let count_file = repo.join("run_count.txt");
    let hdir = repo.join("Haskell");
    let dist_sublib = hdir.join("dist-newstyle/build/x86_64/ghc-9.10.1/umst-formal-0.1.0.0/l/liquid-twins");
    let plan_path = hdir.join("dist-newstyle/cache/plan.json");

    write_exec(&tools.join("z3"), "#!/bin/sh\necho 'Z3 version 5.3.2 - 64 bit'\n");
    write_exec(&tools.join("ghc-9.10.1"), "#!/bin/sh\necho '9.10.1'\n");
    write_exec(
        &tools.join("cabal"),
        &format!(
            "#!/bin/sh\n\
             N=0\n\
             if [ -f '{cnt}' ]; then read -r N < '{cnt}'; fi\n\
             N=$((N + 1))\n\
             echo \"$N\" > '{cnt}'\n\
             /bin/mkdir -p '{h}/dist-newstyle/cache'\n\
             printf '%s' '{plan}' > '{plan_path}'\n\
             echo '[1 of 1] Compiling FixtureTwin ( FixtureTwin.hs, FixtureTwin.o )'\n\
             if [ \"$N\" = \"1\" ]; then\n\
               echo '**** LIQUID: SAFE (4 constraints checked) ****'\n\
               exit 0\n\
             else\n\
               echo '**** LIQUID: UNSAFE ****'\n\
               exit 1\n\
             fi\n",
            cnt = count_file.display(),
            h = hdir.display(),
            plan = plan_json_text(&dist_sublib),
            plan_path = plan_path.display(),
        ),
    );

    let bin = env!("CARGO_BIN_EXE_formal-parity");
    let out = Command::new(bin)
        .args(["liquid-check", "--root", &repo.display().to_string(), "--write"])
        .env("PATH", &tools)
        .output()
        .expect("run formal-parity");

    assert!(
        !out.status.success(),
        "run 1 SAFE + run 2 UNSAFE must be refused"
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("NonReproducibleLiquidSafe"),
        "stderr must name NonReproducibleLiquidSafe: {stderr}"
    );
    assert!(
        stderr.contains("FixtureTwin"),
        "stderr must name disagreeing module FixtureTwin: {stderr}"
    );
    assert!(
        stderr.contains("run 1: SAFE, run 2: UNSAFE"),
        "stderr must report both verdicts: {stderr}"
    );
    assert!(
        !repo.join("liquid_checked.json").exists(),
        "liquid_checked.json must NOT be written when the two fresh runs disagree"
    );

    let _ = std::fs::remove_dir_all(&repo);
}

#[test]
fn liquid_component_dist_dir_matches_sublibrary_and_main_library_plans() {
    let sublib_plan = json!({
        "install-plan": [
            {
                "style": "local",
                "pkg-name": "umst-formal",
                "component-name": "lib",
                "dist-dir": "/work/dist/main"
            },
            {
                "style": "local",
                "pkg-name": "umst-formal",
                "component-name": "lib:liquid-twins",
                "dist-dir": "/work/dist/sublib-exact"
            }
        ]
    });
    assert_eq!(
        liquid_component_dist_dir(&sublib_plan, "umst-formal"),
        Some(PathBuf::from("/work/dist/sublib-exact"))
    );

    let main_only_plan = json!({
        "install-plan": [
            {
                "style": "local",
                "pkg-name": "umst-formal",
                "component-name": "lib",
                "dist-dir": "/work/dist/main"
            }
        ]
    });
    assert_eq!(
        liquid_component_dist_dir(&main_only_plan, "umst-formal"),
        Some(PathBuf::from("/work/dist/main/l/liquid-twins"))
    );

    let comp = LiquidComponent {
        source_dirs: vec![".".to_string()],
        modules: vec!["FixtureTwin".to_string()],
    };
    let mut r1 = BTreeMap::new();
    let mut r2 = BTreeMap::new();
    r1.insert("FixtureTwin".to_string(), "SAFE".to_string());
    r2.insert("FixtureTwin".to_string(), "SAFE".to_string());
    assert!(require_two_fresh_safe_runs(&comp, &r1, &r2, "2026-12-09T04:00:00Z").is_ok());

    r2.insert("FixtureTwin".to_string(), "UNSAFE".to_string());
    let err = require_two_fresh_safe_runs(&comp, &r1, &r2, "2026-12-09T04:00:00Z")
        .expect_err("SAFE vs UNSAFE must refuse");
    assert_eq!(
        err,
        LiquidRefusal::NonReproducibleLiquidSafe {
            module: "FixtureTwin".to_string(),
            run1_verdict: "SAFE".to_string(),
            run2_verdict: "UNSAFE".to_string(),
            stamp: "2026-12-09T04:00:00Z".to_string(),
        }
    );

    r2.clear();
    let err_absent = require_two_fresh_safe_runs(&comp, &r1, &r2, "2026-12-09T04:00:00Z")
        .expect_err("SAFE vs absent must refuse");
    assert!(matches!(
        err_absent,
        LiquidRefusal::NonReproducibleLiquidSafe { ref run2_verdict, .. } if run2_verdict == "absent"
    ));
}
