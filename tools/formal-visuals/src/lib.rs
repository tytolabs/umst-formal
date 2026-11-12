// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! The illustrative visual assets of umst-formal: the burden-decay line chart (PNG), the entropy-split pie (PNG)
//! and the animated decay (GIF). The series loader, the rasteriser and the PNG and GIF encoders live here once;
//! the binary only calls [`generate`]. No plotting crate is in the lockfile, so the encoders are written out
//! (PNG as stored-deflate zlib with CRC-32 and Adler-32; GIF as LZW).

use std::fmt;
use std::path::{Path, PathBuf};

pub const DATA_DIR_ENV: &str = "UMST_VISUAL_DATA_DIR";
pub const SERIES_FILE: &str = "burden_series.json";
pub const README_FILE: &str = "VISUALS_README.txt";
pub const LINE_PNG: &str = "b_t_decay.png";
pub const PIE_PNG: &str = "entropy_split_pie.png";
pub const DECAY_GIF: &str = "b_t_decay.gif";

/// The README the frozen script writes when its optional plotting dependencies are absent.
pub const FROZEN_FALLBACK_README: &str = "Install optional deps: pip install -r requirements-visuals.txt\n\
Then re-run: python3 scripts/generate_visuals.py\n";

/// Where this implementation departs from the frozen script, one entry per difference.
pub const EXPECTED_DIFFERENCES: &[&str] = &[
    "images are rendered by the built-in rasteriser, not matplotlib: pixels differ, pixel dimensions equal",
    "no text is drawn (titles, axis labels, tick labels, legend text, pie labels); the strings are listed in the README",
    "no optional dependencies exist, so the fallback README is never the only output",
    "a series whose t and b differ in length is refused (LengthMismatch); the script fails inside matplotlib",
    "the synthetic series may differ from the script in the last place of a value (powf versus C pow), within POW_TOLERANCE",
    "the pie draws its two wedges without percentage text",
];

// Series constants (the script's synthetic exponential relaxation).
pub const SYNTHETIC_STEPS: usize = 40;
pub const SYNTHETIC_AMPLITUDE: f64 = 1.0;
pub const SYNTHETIC_RATIO: f64 = 0.92;
/// Relative bound on the powf versus C pow difference: a few units in the last place.
pub const POW_TOLERANCE: f64 = 8.0 * f64::EPSILON;

// Figure geometry: inches times dpi, as the script's figsize and dpi.
pub const DPI: u32 = 120;
pub const GIF_DPI: u32 = 100;
pub const LINE_INCHES: (f64, f64) = (6.0, 3.5);
pub const PIE_INCHES: (f64, f64) = (4.0, 4.0);
pub const GIF_INCHES: (f64, f64) = (5.0, 3.0);
pub const PIE_SPLIT: [f64; 2] = [0.72, 0.28];
pub const PIE_START_DEGREES: f64 = 90.0;
pub const FULL_TURN_DEGREES: f64 = 360.0;
pub const GIF_FIRST_FRAME_POINTS: usize = 2;
pub const GIF_MAX_POINTS: usize = 30;
pub const GIF_DELAY_CS: u16 = 15;
pub const GIF_YLIM_FACTOR: f64 = 1.1;
pub const AUTOSCALE_MARGIN: f64 = 0.05;
pub const GRID_DIVISIONS: u32 = 5;

pub type Rgb = [u8; 3];
pub const WHITE: Rgb = [255, 255, 255];
pub const BLACK: Rgb = [0, 0, 0];
pub const BLUE_LINE: Rgb = [0x0d, 0x47, 0xa1];
pub const RED_LINE: Rgb = [0xb7, 0x1c, 0x1c];
pub const GRID: Rgb = [231, 231, 231];
pub const PIE_PRODUCTIVE: Rgb = [0x1f, 0x77, 0xb4];
pub const PIE_WASTE: Rgb = [0xff, 0x7f, 0x0e];
const LINE_WIDTH_PX: i32 = 3;
const PLOT_MARGIN_PX: (i32, i32, i32, i32) = (70, 20, 20, 50); // left, top, right, bottom
const LEGEND_SWATCH: (i32, i32, i32) = (110, 28, 40); // x offset from right, y offset from top, length
const PIE_RADIUS_FRACTION: f64 = 0.4;

#[derive(Debug)]
pub enum VisualsError {
    Read { path: PathBuf, why: String },
    Parse { path: PathBuf, why: String },
    MissingKey { path: PathBuf, key: &'static str },
    NotNumbers { path: PathBuf, key: &'static str },
    LengthMismatch { t: usize, b: usize },
    Write { path: PathBuf, why: String },
    PixelOffPalette { rgb: Rgb },
}

impl fmt::Display for VisualsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Read { path, why } => write!(f, "ReadRefused {}: {why}", path.display()),
            Self::Parse { path, why } => write!(f, "ParseRefused {}: {why}", path.display()),
            Self::MissingKey { path, key } => write!(f, "MissingKey {key} in {}", path.display()),
            Self::NotNumbers { path, key } => write!(f, "NotNumbers {key} in {}", path.display()),
            Self::LengthMismatch { t, b } => write!(f, "LengthMismatch t={t} b={b}"),
            Self::PixelOffPalette { rgb } => write!(f, "PixelOffPalette {rgb:?}"),
            Self::Write { path, why } => write!(f, "WriteRefused {}: {why}", path.display()),
        }
    }
}
impl std::error::Error for VisualsError {}

/// The umst-formal checkout that holds this crate.
pub fn default_repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..").join("..")
}

pub fn synthetic_series() -> (Vec<f64>, Vec<f64>) {
    let t: Vec<f64> = (0..=SYNTHETIC_STEPS).map(|i| i as f64).collect();
    let b = t.iter().map(|&i| SYNTHETIC_AMPLITUDE * SYNTHETIC_RATIO.powf(i)).collect();
    (t, b)
}

fn read_series_file(path: &Path) -> Result<(Vec<f64>, Vec<f64>), VisualsError> {
    let text = std::fs::read_to_string(path)
        .map_err(|e| VisualsError::Read { path: path.to_path_buf(), why: e.to_string() })?;
    let v: serde_json::Value = serde_json::from_str(&text)
        .map_err(|e| VisualsError::Parse { path: path.to_path_buf(), why: e.to_string() })?;
    let column = |key: &'static str| -> Result<Vec<f64>, VisualsError> {
        let arr = v
            .get(key)
            .ok_or(VisualsError::MissingKey { path: path.to_path_buf(), key })?
            .as_array()
            .ok_or(VisualsError::NotNumbers { path: path.to_path_buf(), key })?;
        arr.iter()
            .map(|x| x.as_f64().ok_or(VisualsError::NotNumbers { path: path.to_path_buf(), key }))
            .collect()
    };
    let (t, b) = (column("t")?, column("b")?);
    if t.len() != b.len() {
        return Err(VisualsError::LengthMismatch { t: t.len(), b: b.len() });
    }
    Ok((t, b))
}

/// The script's lookup order: the environment directory, then the bundled fixture, then the synthetic series.
pub fn load_series(env_dir: Option<&str>, root: &Path) -> Result<(Vec<f64>, Vec<f64>), VisualsError> {
    if let Some(dir) = env_dir.filter(|d| !d.is_empty()) {
        let p = Path::new(dir).join(SERIES_FILE);
        if p.is_file() {
            return read_series_file(&p);
        }
    }
    let fp = root.join("visuals").join("fixtures").join(SERIES_FILE);
    if fp.is_file() {
        return read_series_file(&fp);
    }
    Ok(synthetic_series())
}

// ---------------------------------------------------------------- raster

pub struct Canvas {
    pub w: usize,
    pub h: usize,
    pub rgb: Vec<u8>,
}

impl Canvas {
    pub fn new(w: usize, h: usize) -> Self {
        Canvas { w, h, rgb: WHITE.iter().copied().cycle().take(w * h * 3).collect() }
    }
    pub fn put(&mut self, x: i32, y: i32, c: Rgb) {
        if x >= 0 && y >= 0 && (x as usize) < self.w && (y as usize) < self.h {
            let i = (y as usize * self.w + x as usize) * 3;
            self.rgb[i..i + 3].copy_from_slice(&c);
        }
    }
    pub fn line(&mut self, a: (i32, i32), b: (i32, i32), width: i32, c: Rgb) {
        let (dx, dy) = ((b.0 - a.0).abs(), -(b.1 - a.1).abs());
        let (sx, sy) = (if a.0 < b.0 { 1 } else { -1 }, if a.1 < b.1 { 1 } else { -1 });
        let (mut x, mut y, mut err) = (a.0, a.1, dx + dy);
        let half = width / 2;
        loop {
            for oy in -half..=half {
                for ox in -half..=half {
                    self.put(x + ox, y + oy, c);
                }
            }
            if (x, y) == b {
                break;
            }
            let e2 = 2 * err;
            if e2 >= dy {
                err += dy;
                x += sx;
            }
            if e2 <= dx {
                err += dx;
                y += sy;
            }
        }
    }
    pub fn rect_outline(&mut self, l: i32, t: i32, r: i32, b: i32, c: Rgb) {
        self.line((l, t), (r, t), 1, c);
        self.line((r, t), (r, b), 1, c);
        self.line((r, b), (l, b), 1, c);
        self.line((l, b), (l, t), 1, c);
    }
}

fn pixels(inches: f64, dpi: u32) -> usize {
    (inches * dpi as f64).round() as usize
}

fn bounds(v: &[f64]) -> (f64, f64) {
    let lo = v.iter().cloned().fold(f64::INFINITY, f64::min);
    let hi = v.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
    (lo, hi)
}

/// matplotlib's default autoscale: the data range widened by a margin on each side.
fn autoscale(lo: f64, hi: f64) -> (f64, f64) {
    let span = if hi > lo { hi - lo } else { 1.0 };
    (lo - span * AUTOSCALE_MARGIN, hi + span * AUTOSCALE_MARGIN)
}

/// One line chart: axes box, grid, data polyline in `colour`, optional legend swatch.
pub fn line_chart(
    w: usize,
    h: usize,
    t: &[f64],
    b: &[f64],
    xlim: (f64, f64),
    ylim: (f64, f64),
    colour: Rgb,
    legend: bool,
) -> Canvas {
    let mut c = Canvas::new(w, h);
    let (ml, mt, mr, mb) = PLOT_MARGIN_PX;
    let (l, tp, r, bt) = (ml, mt, w as i32 - mr, h as i32 - mb);
    let sx = |x: f64| l + (((x - xlim.0) / (xlim.1 - xlim.0)) * (r - l) as f64).round() as i32;
    let sy = |y: f64| bt - (((y - ylim.0) / (ylim.1 - ylim.0)) * (bt - tp) as f64).round() as i32;
    for k in 0..=GRID_DIVISIONS {
        let gx = l + (r - l) * k as i32 / GRID_DIVISIONS as i32;
        let gy = tp + (bt - tp) * k as i32 / GRID_DIVISIONS as i32;
        c.line((gx, tp), (gx, bt), 1, GRID);
        c.line((l, gy), (r, gy), 1, GRID);
    }
    c.rect_outline(l, tp, r, bt, BLACK);
    for i in 1..t.len().min(b.len()) {
        c.line((sx(t[i - 1]), sy(b[i - 1])), (sx(t[i]), sy(b[i])), LINE_WIDTH_PX, colour);
    }
    if legend {
        let (ox, oy, len) = LEGEND_SWATCH;
        c.line((r - ox, tp + oy), (r - ox + len, tp + oy), LINE_WIDTH_PX, colour);
    }
    c
}

pub fn decay_png_canvas(t: &[f64], b: &[f64]) -> Canvas {
    let (w, h) = (pixels(LINE_INCHES.0, DPI), pixels(LINE_INCHES.1, DPI));
    let (x0, x1) = bounds(t);
    let (y0, y1) = bounds(b);
    line_chart(w, h, t, b, autoscale(x0, x1), autoscale(y0, y1), BLUE_LINE, true)
}

pub fn pie_canvas() -> Canvas {
    let (w, h) = (pixels(PIE_INCHES.0, DPI), pixels(PIE_INCHES.1, DPI));
    let mut c = Canvas::new(w, h);
    let (cx, cy) = (w as f64 / 2.0, h as f64 / 2.0);
    let radius = w as f64 * PIE_RADIUS_FRACTION; // the pie figure is square
    let total: f64 = PIE_SPLIT.iter().sum();
    let first_sweep = PIE_SPLIT[0] / total * FULL_TURN_DEGREES;
    for y in 0..h {
        for x in 0..w {
            let (dx, dy) = (x as f64 + 0.5 - cx, cy - (y as f64 + 0.5));
            if dx.hypot(dy) <= radius {
                let theta = dy.atan2(dx).to_degrees();
                let rel = (theta - PIE_START_DEGREES).rem_euclid(FULL_TURN_DEGREES);
                c.put(x as i32, y as i32, if rel < first_sweep { PIE_PRODUCTIVE } else { PIE_WASTE });
            }
        }
    }
    c
}

// ---------------------------------------------------------------- PNG

pub const PNG_SIGNATURE: [u8; 8] = [0x89, b'P', b'N', b'G', 0x0d, 0x0a, 0x1a, 0x0a];
const STORED_BLOCK_MAX: usize = 65535;
const ADLER_MOD: u32 = 65521;

pub fn crc32(data: &[u8]) -> u32 {
    let mut crc = u32::MAX;
    for &byte in data {
        crc ^= byte as u32;
        for _ in 0..8 {
            crc = if crc & 1 == 1 { (crc >> 1) ^ 0xEDB8_8320 } else { crc >> 1 };
        }
    }
    !crc
}

pub fn adler32(data: &[u8]) -> u32 {
    let (mut a, mut b) = (1u32, 0u32);
    for &x in data {
        a = (a + x as u32) % ADLER_MOD;
        b = (b + a) % ADLER_MOD;
    }
    (b << 16) | a
}

fn chunk(out: &mut Vec<u8>, kind: &[u8; 4], body: &[u8]) {
    out.extend_from_slice(&(body.len() as u32).to_be_bytes());
    let mut crc_in = kind.to_vec();
    crc_in.extend_from_slice(body);
    out.extend_from_slice(&crc_in);
    out.extend_from_slice(&crc32(&crc_in).to_be_bytes());
}

/// Truecolour 8-bit PNG, filter type 0, zlib stored blocks.
pub fn encode_png(c: &Canvas) -> Vec<u8> {
    let mut raw = Vec::with_capacity((c.w * 3 + 1) * c.h);
    for row in c.rgb.chunks(c.w * 3) {
        raw.push(0);
        raw.extend_from_slice(row);
    }
    let mut z = vec![0x78, 0x01];
    let mut blocks = raw.chunks(STORED_BLOCK_MAX).peekable();
    while let Some(blk) = blocks.next() {
        z.push(u8::from(blocks.peek().is_none()));
        z.extend_from_slice(&(blk.len() as u16).to_le_bytes());
        z.extend_from_slice(&(!(blk.len() as u16)).to_le_bytes());
        z.extend_from_slice(blk);
    }
    z.extend_from_slice(&adler32(&raw).to_be_bytes());
    let mut ihdr = Vec::new();
    ihdr.extend_from_slice(&(c.w as u32).to_be_bytes());
    ihdr.extend_from_slice(&(c.h as u32).to_be_bytes());
    ihdr.extend_from_slice(&[8, 2, 0, 0, 0]);
    let mut out = PNG_SIGNATURE.to_vec();
    chunk(&mut out, b"IHDR", &ihdr);
    chunk(&mut out, b"IDAT", &z);
    chunk(&mut out, b"IEND", &[]);
    out
}

// ---------------------------------------------------------------- GIF

const GIF_PALETTE: [Rgb; 4] = [WHITE, BLACK, RED_LINE, GRID];
const GIF_MIN_CODE: u32 = 2;
const GIF_MAX_CODE_BITS: u32 = 12;
const GIF_TABLE_LIMIT: u32 = 1 << GIF_MAX_CODE_BITS;

struct BitWriter {
    out: Vec<u8>,
    acc: u32,
    n: u32,
}
impl BitWriter {
    fn put(&mut self, code: u32, size: u32) {
        self.acc |= code << self.n;
        self.n += size;
        while self.n >= 8 {
            self.out.push((self.acc & 0xff) as u8);
            self.acc >>= 8;
            self.n -= 8;
        }
    }
    fn finish(mut self) -> Vec<u8> {
        if self.n > 0 {
            self.out.push(self.acc as u8);
        }
        self.out
    }
}

pub fn lzw_encode(indices: &[u8]) -> Vec<u8> {
    use std::collections::HashMap;
    let clear = 1u32 << GIF_MIN_CODE;
    let eoi = clear + 1;
    let first_free = clear + 2;
    let start_size = GIF_MIN_CODE + 1;
    let mut w = BitWriter { out: Vec::new(), acc: 0, n: 0 };
    let (mut dict, mut next, mut size): (HashMap<(u32, u8), u32>, u32, u32) = (HashMap::new(), first_free, start_size);
    w.put(clear, size);
    let mut it = indices.iter();
    if let Some(&first) = it.next() {
        let mut prefix = first as u32;
        for &px in it {
            if let Some(&code) = dict.get(&(prefix, px)) {
                prefix = code;
                continue;
            }
            w.put(prefix, size);
            if next < GIF_TABLE_LIMIT {
                dict.insert((prefix, px), next);
                next += 1;
                if next > (1 << size) && size < GIF_MAX_CODE_BITS {
                    size += 1;
                }
            } else {
                w.put(clear, size);
                dict.clear();
                next = first_free;
                size = start_size;
            }
            prefix = px as u32;
        }
        w.put(prefix, size);
    }
    w.put(eoi, size);
    w.finish()
}

fn palette_index(px: &[u8]) -> Result<u8, VisualsError> {
    GIF_PALETTE
        .iter()
        .position(|p| p == px)
        .map(|i| i as u8)
        .ok_or(VisualsError::PixelOffPalette { rgb: [px[0], px[1], px[2]] })
}

pub fn encode_gif(frames: &[Canvas], delay_cs: u16) -> Result<Vec<u8>, VisualsError> {
    let (w, h) = frames.first().map(|f| (f.w, f.h)).unwrap_or((0, 0));
    let mut out = b"GIF89a".to_vec();
    out.extend_from_slice(&(w as u16).to_le_bytes());
    out.extend_from_slice(&(h as u16).to_le_bytes());
    out.extend_from_slice(&[0x80 | 0x70 | (GIF_MIN_CODE as u8 - 1), 0, 0]);
    for p in GIF_PALETTE {
        out.extend_from_slice(&p);
    }
    out.extend_from_slice(&[0x21, 0xff, 0x0b]);
    out.extend_from_slice(b"NETSCAPE2.0");
    out.extend_from_slice(&[3, 1, 0, 0, 0]); // loop forever
    for f in frames {
        out.extend_from_slice(&[0x21, 0xf9, 4, 0]);
        out.extend_from_slice(&delay_cs.to_le_bytes());
        out.extend_from_slice(&[0, 0]);
        out.push(0x2c);
        out.extend_from_slice(&[0, 0, 0, 0]);
        out.extend_from_slice(&(f.w as u16).to_le_bytes());
        out.extend_from_slice(&(f.h as u16).to_le_bytes());
        out.push(0);
        out.push(GIF_MIN_CODE as u8);
        let idx: Vec<u8> = f.rgb.chunks(3).map(palette_index).collect::<Result<_, _>>()?;
        for sub in lzw_encode(&idx).chunks(255) {
            out.push(sub.len() as u8);
            out.extend_from_slice(sub);
        }
        out.push(0);
    }
    out.push(0x3b);
    Ok(out)
}

/// The animation frames: the first k points of the series for k in 2 .. min(len, 30), y-axis 0 .. max*1.1.
pub fn gif_frames(t: &[f64], b: &[f64]) -> Vec<Canvas> {
    let (w, h) = (pixels(GIF_INCHES.0, GIF_DPI), pixels(GIF_INCHES.1, GIF_DPI));
    let ymax = bounds(b).1 * GIF_YLIM_FACTOR;
    (GIF_FIRST_FRAME_POINTS..b.len().min(GIF_MAX_POINTS))
        .map(|k| {
            let (x0, x1) = bounds(&t[..k]);
            line_chart(w, h, &t[..k], &b[..k], autoscale(x0, x1), (0.0, ymax), RED_LINE, false)
        })
        .collect()
}

// ---------------------------------------------------------------- generation

fn write(path: &Path, bytes: &[u8]) -> Result<(), VisualsError> {
    std::fs::write(path, bytes).map_err(|e| VisualsError::Write { path: path.to_path_buf(), why: e.to_string() })
}

/// The text of the README this implementation writes.
pub fn readme_text() -> String {
    let mut s = String::from("Generated by tools/formal-visuals (cargo run -p formal-visuals --bin generate_visuals).\n");
    s.push_str(&format!("{LINE_PNG}: B(t) surrogate; title \"Exponential learning / burden decay (illustrative)\"; x \"step\"; y \"burden (arb.)\".\n"));
    s.push_str(&format!("{PIE_PNG}: productive Q 72%, waste Q 28%; title \"Entropy split (illustrative)\".\n"));
    s.push_str(&format!("{DECAY_GIF}: animated decay (preview); x \"step\"; y \"burden\".\n"));
    s.push_str("Text is not drawn on the images.\n");
    s
}

/// Write the three images and the README under `root/visuals/out`; returns the paths written.
pub fn generate(root: &Path, env_dir: Option<&str>) -> Result<Vec<PathBuf>, VisualsError> {
    let (t, b) = load_series(env_dir, root)?;
    let out = root.join("visuals").join("out");
    std::fs::create_dir_all(&out).map_err(|e| VisualsError::Write { path: out.clone(), why: e.to_string() })?;
    let mut written = Vec::new();
    let mut emit = |name: &str, bytes: Vec<u8>| -> Result<(), VisualsError> {
        let p = out.join(name);
        write(&p, &bytes)?;
        written.push(p);
        Ok(())
    };
    emit(LINE_PNG, encode_png(&decay_png_canvas(&t, &b)))?;
    emit(PIE_PNG, encode_png(&pie_canvas()))?;
    emit(DECAY_GIF, encode_gif(&gif_frames(&t, &b), GIF_DELAY_CS)?)?;
    emit(README_FILE, readme_text().into_bytes())?;
    Ok(written)
}
