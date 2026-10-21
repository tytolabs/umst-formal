// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! `constants-gen (--check | --write) [--root DIR]`: the edge of the constants generator. It reads the table and the
//! generated files, hands their text to the pure `constants_gen::generate`, and writes or compares the result.

use constants_gen::{generate, selftest, stale, Generated, Inputs, ReadmeState, Refusal};
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

enum Mode {
    Check,
    Write,
}

fn parse_args(args: &[String]) -> Result<(Mode, PathBuf), Refusal> {
    let usage = |detail: &str| Refusal::Usage {
        detail: detail.to_string(),
    };
    let mut mode = None;
    let mut root = PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."));
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--check" if mode.is_none() => mode = Some(Mode::Check),
            "--write" if mode.is_none() => mode = Some(Mode::Write),
            "--root" => {
                root = PathBuf::from(it.next().ok_or_else(|| usage("--root needs a directory"))?)
            }
            other => return Err(usage(&format!("unexpected argument {other}"))),
        }
    }
    Ok((mode.ok_or_else(|| usage("no mode given"))?, root))
}

fn read_required(path: &Path) -> Result<String, Refusal> {
    std::fs::read_to_string(path).map_err(|e| Refusal::Io {
        path: path.display().to_string(),
        detail: e.to_string(),
    })
}

fn read_optional(path: &Path) -> Result<Option<String>, Refusal> {
    match std::fs::read_to_string(path) {
        Ok(t) => Ok(Some(t)),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(Refusal::Io {
            path: path.display().to_string(),
            detail: e.to_string(),
        }),
    }
}

fn run(mode: &Mode, root: &Path) -> Result<String, Vec<Refusal>> {
    let failures = selftest();
    if !failures.is_empty() {
        return Err(failures
            .into_iter()
            .map(|f| Refusal::Io {
                path: "selftest".into(),
                detail: format!("the generator drops a stated uncertainty: {f}"),
            })
            .collect());
    }
    let one = |r: Refusal| vec![r];
    let root = root.canonicalize().map_err(|e| {
        one(Refusal::Io {
            path: root.display().to_string(),
            detail: e.to_string(),
        })
    })?;
    let constants = read_required(&root.join("constants/constants.json")).map_err(one)?;
    let parity = read_optional(&root.join("formal_parity.json")).map_err(one)?;
    let lakefile = read_optional(&root.join("Lean/lakefile.lean")).map_err(one)?;
    let readme = read_optional(&root.join("README.md")).map_err(one)?;
    let dir_name = root
        .file_name()
        .map_or(String::new(), |n| n.to_string_lossy().into_owned());
    let g: Generated = generate(&Inputs {
        constants_json: &constants,
        parity_json: parity.as_deref(),
        lakefile: lakefile.as_deref(),
        dir_name: &dir_name,
        readme: readme.as_deref(),
    })?;
    let mut existing = HashMap::new();
    for (p, _) in &g.files {
        if let Some(t) = read_optional(&root.join(p)).map_err(one)? {
            existing.insert(p.clone(), t);
        }
    }
    let check = matches!(mode, Mode::Check);
    let paths = stale(&g, &existing, check);
    if check {
        return if paths.is_empty() {
            Ok("OK: constants are current".into())
        } else {
            Err(vec![Refusal::Stale { paths }])
        };
    }
    for (p, text) in g.files.iter().filter(|(p, _)| paths.contains(p)) {
        let full = root.join(p);
        if let Some(dir) = full.parent() {
            std::fs::create_dir_all(dir).map_err(|e| {
                one(Refusal::Io {
                    path: dir.display().to_string(),
                    detail: e.to_string(),
                })
            })?;
        }
        std::fs::write(&full, text).map_err(|e| {
            one(Refusal::Io {
                path: full.display().to_string(),
                detail: e.to_string(),
            })
        })?;
    }
    if let ReadmeState::Updated(text) = &g.readme {
        let full = root.join("README.md");
        std::fs::write(&full, text).map_err(|e| {
            one(Refusal::Io {
                path: full.display().to_string(),
                detail: e.to_string(),
            })
        })?;
    }
    Ok(format!(
        "wrote: {}",
        if paths.is_empty() {
            "nothing changed".to_string()
        } else {
            paths.join(", ")
        }
    ))
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let result = parse_args(&args)
        .map_err(|r| vec![r])
        .and_then(|(mode, root)| run(&mode, &root));
    match result {
        Ok(msg) => {
            println!("{msg}");
            ExitCode::SUCCESS
        }
        Err(refusals) => {
            for r in &refusals {
                eprintln!("FAIL: {r}");
            }
            ExitCode::FAILURE
        }
    }
}
