// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! Entry point: `generate_visuals [REPO_ROOT]` writes visuals/out under the repository root (default: the
//! umst-formal checkout that holds this crate). All logic lives in the library.

use std::path::PathBuf;

fn main() {
    let root = std::env::args_os()
        .nth(1)
        .map(PathBuf::from)
        .unwrap_or_else(formal_visuals::default_repo_root);
    let env = std::env::var(formal_visuals::DATA_DIR_ENV).ok();
    match formal_visuals::generate(&root, env.as_deref()) {
        Ok(written) => {
            for p in written {
                println!("Wrote {}", p.display());
            }
        }
        Err(e) => {
            eprintln!("generate_visuals: {e}");
            std::process::exit(1);
        }
    }
}
