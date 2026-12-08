// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0

//! Tests for `LIQUID-CHECK-REFUSES-STALE-Z3`:
//! 1. A `PATH` with stale `z3` (`4.8.12`) ahead of modern `z3` (`5.3.2`) selects
//!    the modern `5.3.2` directory and prepends it to `cabal`'s `PATH`.
//! 2. A `PATH` holding only stale `z3` (`4.8.12`) refuses immediately with
//!    `LiquidZ3TooOld` naming `4.8.12` and `>= 4.13.0` without invoking `cabal`.
//! 3. An empty `PATH` still refuses with `LiquidToolAbsent`.

use formal_parity::liquid::{
    parse_z3_version, prepend_dir_to_path, select_z3_on_path, LiquidRefusal,
};
use std::ffi::OsStr;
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

fn make_minimal_liquid_repo(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "formal-parity-z3-floor-{tag}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create repo dir");
    write_file(&dir.join("umst.toml"), "path = \"umst/umst-formal-z3-fixture\"\n");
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

#[test]
fn path_with_stale_z3_ahead_of_modern_z3_selects_modern_dir_for_cabal() {
    assert_eq!(parse_z3_version("Z3 version 4.8.12 - 64 bit"), Some((4, 8, 12)));
    assert_eq!(parse_z3_version("Z3 version 5.3.2 - 64 bit"), Some((5, 3, 2)));

    let repo = make_minimal_liquid_repo("prefer-modern");
    let stale_dir = repo.join("bin-stale");
    let modern_dir = repo.join("bin-modern");
    let tools_dir = repo.join("bin-tools");
    let seen_path_file = repo.join("cabal_seen_path.txt");
    let seen_z3_ver_file = repo.join("cabal_seen_z3_ver.txt");

    write_exec(&stale_dir.join("z3"), "#!/bin/sh\necho 'Z3 version 4.8.12 - 64 bit'\n");
    write_exec(&modern_dir.join("z3"), "#!/bin/sh\necho 'Z3 version 5.3.2 - 64 bit'\n");
    write_exec(&tools_dir.join("ghc-9.10.1"), "#!/bin/sh\necho '9.10.1'\n");
    write_exec(
        &tools_dir.join("cabal"),
        &format!(
            "#!/bin/sh\nprintf '%s' \"$PATH\" > '{}'\nz3 --version > '{}'\nexit 1\n",
            seen_path_file.display(),
            seen_z3_ver_file.display()
        ),
    );

    let joined_path =
        std::env::join_paths([&stale_dir, &modern_dir, &tools_dir]).expect("join PATH");
    let selected = select_z3_on_path(
        Some(joined_path.as_os_str()),
        &|p| p.is_file(),
        &|p| {
            let out = Command::new(p).arg("--version").output().expect("run z3");
            Ok(String::from_utf8_lossy(&out.stdout).trim().to_string())
        },
    )
    .expect("modern z3 must be selected over stale z3");
    assert_eq!(selected.path, modern_dir.join("z3"));
    assert_eq!(selected.version, (5, 3, 2));

    let prepended = prepend_dir_to_path(&modern_dir, Some(joined_path.as_os_str()))
        .expect("prepend modern_dir");
    let first_dir = std::env::split_paths(&prepended).next().expect("first dir");
    assert_eq!(first_dir, modern_dir);

    let bin = env!("CARGO_BIN_EXE_formal-parity");
    let _out = Command::new(bin)
        .args(["liquid-check", "--root", &repo.display().to_string()])
        .env("PATH", &joined_path)
        .output()
        .expect("run formal-parity");

    let seen_path = std::fs::read_to_string(&seen_path_file)
        .expect("fake cabal must have been invoked with isolated modern z3 shim prepended to PATH");
    let cabal_first_dir = std::env::split_paths(&seen_path)
        .next()
        .expect("first dir of cabal PATH");
    assert_ne!(
        cabal_first_dir, modern_dir,
        "cabal PATH must prepend an isolated z3-only shim dir rather than modern_dir itself: {seen_path}"
    );
    assert!(
        !cabal_first_dir.exists(),
        "isolated z3 shim dir must be cleaned up on exit: {}",
        cabal_first_dir.display()
    );
    let seen_z3_ver = std::fs::read_to_string(&seen_z3_ver_file)
        .expect("cabal must have been able to invoke z3 --version via isolated shim");
    assert_eq!(seen_z3_ver.trim(), "Z3 version 5.3.2 - 64 bit");

    let _ = std::fs::remove_dir_all(&repo);
}

#[test]
fn modern_z3_sibling_cabal_never_shadows_caller_cabal() {
    let repo = make_minimal_liquid_repo("no-shadow-cabal");
    let caller_dir = repo.join("bin-ghcup");
    let z3_dir = repo.join("bin-homebrew");
    let caller_log = repo.join("caller_cabal.log");
    let decoy_marker = repo.join("decoy_cabal_invoked.marker");

    // Caller's preferred cabal and ghc live earlier on PATH (like ~/.ghcup/bin).
    write_exec(&caller_dir.join("ghc-9.10.1"), "#!/bin/sh\necho '9.10.1'\n");
    write_exec(
        &caller_dir.join("cabal"),
        &format!(
            "#!/bin/sh\n{{ echo 'caller-cabal'; z3 --version; ghc-9.10.1 --version; printf '%s\\n' \"$PATH\"; }} > '{}'\nexit 1\n",
            caller_log.display()
        ),
    );

    // Modern z3 lives in a later directory that ALSO holds decoy cabal & ghc (like a shared system bin dir).
    write_exec(&z3_dir.join("z3"), "#!/bin/sh\necho 'Z3 version 5.3.2 - 64 bit'\n");
    write_exec(
        &z3_dir.join("cabal"),
        &format!(
            "#!/bin/sh\necho 'SHADOWED_BY_Z3_DIR' > '{}'\nexit 99\n",
            decoy_marker.display()
        ),
    );
    write_exec(
        &z3_dir.join("ghc-9.10.1"),
        "#!/bin/sh\necho 'SHADOWED_GHC'\n",
    );

    let joined_path = std::env::join_paths([&caller_dir, &z3_dir]).expect("join PATH");
    let bin = env!("CARGO_BIN_EXE_formal-parity");
    let _out = Command::new(bin)
        .args(["liquid-check", "--root", &repo.display().to_string()])
        .env("PATH", &joined_path)
        .output()
        .expect("run formal-parity");

    assert!(
        !decoy_marker.exists(),
        "sibling cabal in z3's directory must NEVER shadow caller's earlier cabal on PATH"
    );
    let log = std::fs::read_to_string(&caller_log)
        .expect("caller's cabal must have been invoked");
    let mut lines = log.lines();
    assert_eq!(lines.next(), Some("caller-cabal"));
    assert_eq!(lines.next(), Some("Z3 version 5.3.2 - 64 bit"));
    assert_eq!(lines.next(), Some("9.10.1"));
    let seen_path = lines.next().expect("PATH line");
    let first_dir = std::env::split_paths(seen_path)
        .next()
        .expect("first dir in cabal PATH");
    assert_ne!(
        first_dir, z3_dir,
        "z3_dir itself must never be prepended ahead of caller_dir: {seen_path}"
    );
    assert!(
        !first_dir.exists(),
        "isolated z3 shim dir must be removed after liquid-check exits"
    );

    let _ = std::fs::remove_dir_all(&repo);
}

#[test]
fn path_with_only_stale_z3_refuses_immediately_without_invoking_cabal() {
    let repo = make_minimal_liquid_repo("refuse-stale");
    let stale_dir = repo.join("bin-stale");
    let tools_dir = repo.join("bin-tools");
    let cabal_marker = repo.join("cabal_was_invoked.marker");

    write_exec(&stale_dir.join("z3"), "#!/bin/sh\necho 'Z3 version 4.8.12 - 64 bit'\n");
    write_exec(&tools_dir.join("ghc-9.10.1"), "#!/bin/sh\necho '9.10.1'\n");
    write_exec(
        &tools_dir.join("cabal"),
        &format!("#!/bin/sh\ntouch '{}'\nexit 0\n", cabal_marker.display()),
    );

    let joined_path = std::env::join_paths([&stale_dir, &tools_dir]).expect("join PATH");
    let bin = env!("CARGO_BIN_EXE_formal-parity");
    let out = Command::new(bin)
        .args(["liquid-check", "--root", &repo.display().to_string()])
        .env("PATH", &joined_path)
        .output()
        .expect("run formal-parity");

    assert!(
        !out.status.success(),
        "stale z3 4.8.12 must be refused; stdout={} stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("LiquidZ3TooOld"),
        "stderr must name LiquidZ3TooOld: {stderr}"
    );
    assert!(
        stderr.contains("4.8.12"),
        "stderr must name found version 4.8.12: {stderr}"
    );
    assert!(
        stderr.contains(">= 4.13.0"),
        "stderr must name minimum version >= 4.13.0: {stderr}"
    );
    assert!(
        !cabal_marker.exists(),
        "cabal must NEVER be invoked when only stale z3 exists on PATH"
    );

    let _ = std::fs::remove_dir_all(&repo);
}

#[test]
fn empty_path_refuses_with_liquid_tool_absent() {
    let err_empty = select_z3_on_path(
        Some(OsStr::new("")),
        &|_| false,
        &|_| Ok(String::new()),
    )
    .expect_err("empty PATH must refuse");
    assert_eq!(
        err_empty,
        LiquidRefusal::ToolAbsent {
            program: "z3".to_string(),
            searched: 0,
        }
    );
    assert!(err_empty.to_string().contains("LiquidToolAbsent"));

    let err_none = select_z3_on_path(None, &|_| false, &|_| Ok(String::new()))
        .expect_err("unset PATH must refuse");
    assert_eq!(
        err_none,
        LiquidRefusal::ToolAbsent {
            program: "z3".to_string(),
            searched: 0,
        }
    );
}
