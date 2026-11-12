// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! Differential check of formal-visuals against the frozen scripts/generate_visuals.py on the committed fixture:
//! the series loader, the fallback README, the output file names, the image dimensions and the GIF frame count
//! agree with the script run in a scratch copy of the repository layout; the script carries its superseded header.
//! Expected differences are listed in formal_visuals::EXPECTED_DIFFERENCES.

use formal_visuals as fv;
use std::path::{Path, PathBuf};
use std::process::Command;

const HEADER: &str = "Superseded by FORMAL-VISUALS-IN-RUST";
const HEADER_SCAN_LINES: usize = 4;

fn repo() -> PathBuf {
    fv::default_repo_root().canonicalize().unwrap()
}

fn scratch(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("formal-visuals-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// A scratch repository layout holding the frozen script (and the fixture when asked).
fn frozen_layout(tag: &str, with_fixture: bool) -> PathBuf {
    let root = scratch(tag);
    std::fs::create_dir_all(root.join("scripts")).unwrap();
    std::fs::copy(repo().join("scripts/generate_visuals.py"), root.join("scripts/generate_visuals.py")).unwrap();
    if with_fixture {
        let fx = root.join("visuals/fixtures");
        std::fs::create_dir_all(&fx).unwrap();
        std::fs::copy(repo().join("visuals/fixtures").join(fv::SERIES_FILE), fx.join(fv::SERIES_FILE)).unwrap();
    }
    root
}

fn python_series(root: &Path, env_dir: Option<&Path>) -> (Vec<f64>, Vec<f64>) {
    let code = "import importlib.util,json,sys\n\
        s=importlib.util.spec_from_file_location('g',sys.argv[1]);m=importlib.util.module_from_spec(s);s.loader.exec_module(m)\n\
        t,b=m._load_series();print(json.dumps([t,b]))";
    let mut cmd = Command::new("python3");
    cmd.args(["-c", code]).arg(root.join("scripts/generate_visuals.py")).env_remove(fv::DATA_DIR_ENV);
    if let Some(d) = env_dir {
        cmd.env(fv::DATA_DIR_ENV, d);
    }
    let out = cmd.output().expect("python3");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let v: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    let col = |i: usize| v[i].as_array().unwrap().iter().map(|x| x.as_f64().unwrap()).collect();
    (col(0), col(1))
}

#[test]
fn series_from_the_fixture_equals_the_scripts() {
    let root = frozen_layout("fixture", true);
    let (pt, pb) = python_series(&root, None);
    let (rt, rb) = fv::load_series(None, &root).unwrap();
    assert_eq!((pt, pb), (rt, rb));
}

#[test]
fn series_from_the_environment_directory_equals_the_scripts() {
    let root = frozen_layout("envdir", true);
    let data = scratch("envdata");
    std::fs::write(data.join(fv::SERIES_FILE), r#"{"t":[0,2,4.5],"b":[3,1.5,0.25]}"#).unwrap();
    let (pt, pb) = python_series(&root, Some(&data));
    let (rt, rb) = fv::load_series(data.to_str(), &root).unwrap();
    assert_eq!((pt, pb), (rt.clone(), rb));
    assert_eq!(rt, vec![0.0, 2.0, 4.5]);
}

#[test]
fn synthetic_series_equals_the_scripts_to_the_last_place() {
    let root = frozen_layout("synthetic", false);
    let (pt, pb) = python_series(&root, None);
    let (rt, rb) = fv::load_series(None, &root).unwrap();
    assert_eq!(rt.len(), 41); // the script's range(0, 41)
    assert_eq!(pt, rt);
    // expected difference: C pow and Rust powf may differ in the last place
    for (p, r) in pb.iter().zip(&rb) {
        assert!((p - r).abs() <= 2e-15 * p.abs(), "{p} vs {r}");
    }
}

#[test]
fn fallback_readme_equals_the_scripts_when_it_is_the_scripts_output() {
    let root = frozen_layout("readme", true);
    let run = Command::new("python3").arg(root.join("scripts/generate_visuals.py")).output().unwrap();
    assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
    let out = root.join("visuals/out");
    match std::fs::read_to_string(out.join(fv::README_FILE)) {
        Ok(text) => assert_eq!(text, fv::FROZEN_FALLBACK_README),
        Err(_) => {
            // plotting dependencies present: the script wrote the figures instead
            assert!(out.join("b_t_decay.png").is_file() && out.join("entropy_split_pie.png").is_file());
        }
    }
}

fn png_info(bytes: &[u8]) -> (u32, u32, Vec<u8>) {
    assert_eq!(&bytes[..8], &[0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]);
    let (mut pos, mut dims, mut z) = (8, (0, 0), Vec::new());
    while pos < bytes.len() {
        let len = u32::from_be_bytes(bytes[pos..pos + 4].try_into().unwrap()) as usize;
        let kind = &bytes[pos + 4..pos + 8];
        let body = &bytes[pos + 8..pos + 8 + len];
        let crc = u32::from_be_bytes(bytes[pos + 8 + len..pos + 12 + len].try_into().unwrap());
        assert_eq!(crc, fv::crc32(&bytes[pos + 4..pos + 8 + len]), "chunk crc");
        match kind {
            b"IHDR" => dims = (u32::from_be_bytes(body[..4].try_into().unwrap()), u32::from_be_bytes(body[4..8].try_into().unwrap())),
            b"IDAT" => z.extend_from_slice(body),
            _ => {}
        }
        pos += 12 + len;
    }
    // inflate stored blocks
    let (mut raw, mut p) = (Vec::new(), 2);
    loop {
        let last = z[p] & 1 == 1;
        let n = u16::from_le_bytes([z[p + 1], z[p + 2]]) as usize;
        raw.extend_from_slice(&z[p + 5..p + 5 + n]);
        p += 5 + n;
        if last {
            break;
        }
    }
    assert_eq!(u32::from_be_bytes(z[p..p + 4].try_into().unwrap()), fv::adler32(&raw), "adler");
    (dims.0, dims.1, raw)
}

fn lzw_decode(data: &[u8], min: u32) -> Vec<u8> {
    let (clear, eoi) = (1u32 << min, (1u32 << min) + 1);
    let (mut table, mut out): (Vec<Vec<u8>>, Vec<u8>) = (Vec::new(), Vec::new());
    let reset = |t: &mut Vec<Vec<u8>>| {
        t.clear();
        for i in 0..clear {
            t.push(vec![i as u8]);
        }
        t.push(vec![]);
        t.push(vec![]);
    };
    reset(&mut table);
    let (mut size, mut acc, mut n, mut prev) = (min + 1, 0u32, 0u32, None::<Vec<u8>>);
    for &byte in data {
        acc |= (byte as u32) << n;
        n += 8;
        while n >= size {
            let code = acc & ((1 << size) - 1);
            acc >>= size;
            n -= size;
            if code == clear {
                reset(&mut table);
                size = min + 1;
                prev = None;
                continue;
            }
            if code == eoi {
                return out;
            }
            let entry = if (code as usize) < table.len() {
                table[code as usize].clone()
            } else {
                let mut e = prev.clone().unwrap();
                e.push(prev.as_ref().unwrap()[0]);
                e
            };
            out.extend_from_slice(&entry);
            if let Some(p) = prev.take() {
                let mut e = p;
                e.push(entry[0]);
                if table.len() < 4096 {
                    table.push(e);
                }
            }
            if table.len() == (1 << size) && size < 12 {
                size += 1;
            }
            prev = Some(entry);
        }
    }
    out
}

#[test]
fn outputs_carry_the_scripts_names_and_figure_sizes() {
    let root = scratch("outputs");
    std::fs::create_dir_all(root.join("visuals/fixtures")).unwrap();
    std::fs::copy(repo().join("visuals/fixtures").join(fv::SERIES_FILE), root.join("visuals/fixtures").join(fv::SERIES_FILE)).unwrap();
    let written = fv::generate(&root, None).unwrap();
    let names: Vec<_> = written.iter().map(|p| p.file_name().unwrap().to_str().unwrap().to_string()).collect();
    assert_eq!(names, ["b_t_decay.png", "entropy_split_pie.png", "b_t_decay.gif", "VISUALS_README.txt"]);
    let out = root.join("visuals/out");
    // figsize x dpi from the script: 6x3.5 at 120, 4x4 at 120
    let (w, h, raw) = png_info(&std::fs::read(out.join("b_t_decay.png")).unwrap());
    assert_eq!((w, h), (720, 420));
    assert_eq!(raw.len(), (720 * 3 + 1) * 420);
    assert!(raw.iter().any(|&b| b != 0xff), "line chart is not blank");
    let (w, h, _) = png_info(&std::fs::read(out.join("entropy_split_pie.png")).unwrap());
    assert_eq!((w, h), (480, 480));

    // GIF: 5x3 at 100 dpi; frames = the script's range(2, min(len(b), 30))
    let (_, series_b) = python_series(&frozen_layout("gifseries", true), None);
    let expected_frames = series_b.len().min(30) - 2;
    let gif = std::fs::read(out.join("b_t_decay.gif")).unwrap();
    assert_eq!(&gif[..6], b"GIF89a");
    assert_eq!((u16::from_le_bytes([gif[6], gif[7]]), u16::from_le_bytes([gif[8], gif[9]])), (500, 300));
    let frames = fv::gif_frames(&fv::load_series(None, &root).unwrap().0, &series_b);
    assert_eq!(frames.len(), expected_frames);
    let app = gif.windows(11).position(|w| w == b"NETSCAPE2.0").unwrap();
    let mut pos = app + 11 + 5; // application block body and terminator
    while gif[pos] == 0x21 {
        pos += 2 + 1 + gif[pos + 2] as usize + 1;
    }
    let mut decoded = 0;
    while gif[pos] == 0x2c {
        let min = gif[pos + 10] as u32;
        let (mut p, mut data) = (pos + 11, Vec::new());
        while gif[p] != 0 {
            let n = gif[p] as usize;
            data.extend_from_slice(&gif[p + 1..p + 1 + n]);
            p += 1 + n;
        }
        let pixels = lzw_decode(&data, min);
        assert_eq!(pixels.len(), 500 * 300);
        let want: Vec<u8> = frames[decoded].rgb.chunks(3).map(|c| [[255u8, 255, 255], [0, 0, 0], [0xb7, 0x1c, 0x1c], [231, 231, 231]].iter().position(|q| q == c).unwrap() as u8).collect();
        assert_eq!(pixels, want, "frame {decoded} round-trips through LZW");
        decoded += 1;
        pos = p + 1;
        while gif[pos] == 0x21 {
            pos += 2 + 1 + gif[pos + 2] as usize + 1; // extension: introducer, label, size, body, terminator
        }
    }
    assert_eq!(decoded, expected_frames);
    assert_eq!(*gif.last().unwrap(), 0x3b);
}

#[test]
fn refusals_are_typed() {
    let root = scratch("refusals");
    let data = scratch("refusals-data");
    let put = |s: &str| std::fs::write(data.join(fv::SERIES_FILE), s).unwrap();
    let load = || fv::load_series(data.to_str(), &root);
    put("{not json");
    assert!(matches!(load(), Err(fv::VisualsError::Parse { .. })));
    put(r#"{"t":[1]}"#);
    assert!(matches!(load(), Err(fv::VisualsError::MissingKey { key: "b", .. })));
    put(r#"{"t":["x"],"b":[1]}"#);
    assert!(matches!(load(), Err(fv::VisualsError::NotNumbers { key: "t", .. })));
    put(r#"{"t":[1,2],"b":[1]}"#);
    assert!(matches!(load(), Err(fv::VisualsError::LengthMismatch { t: 2, b: 1 })));
}

#[test]
fn each_replaced_script_carries_the_superseded_header() {
    let text = std::fs::read_to_string(repo().join("scripts/generate_visuals.py")).unwrap();
    let head: Vec<&str> = text.lines().take(HEADER_SCAN_LINES).collect();
    assert!(head.iter().any(|l| l.trim_start_matches('#').trim() == HEADER), "header missing in {head:?}");
}
