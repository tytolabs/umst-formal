// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! `CONSTANTS-STEEL-ALUMINIUM-DENSITY`: the structural steel and aluminium alloy mass densities reach
//! the Rust runtime unchanged from the constants source.
//!
//! The reference of every check is read at test time from a file other than `constants-rs/src/lib.rs`:
//! the source table `constants/constants.json` (the row and the text of the authority it names) and
//! the forms the four proof languages carry (`Lean`, `Coq`, `Agda`, `Haskell`). The runtime side is the
//! pinned `const` and the `ROWS` entry of `umst_constants`. A drift in any one of the six files fails
//! a test; none compares a runtime constant with itself.
//!
//! The values in `CASES` are test inputs (Cited): the unit mass each named standard states, as the
//! authority rows `EN1993-1-2` and `EN1999-1-1` of the source table record it.

use umst_constants::{Kind, Row, ALUMINIUM_ALLOY_DENSITY, ROWS, STRUCTURAL_STEEL_DENSITY};

const SOURCE: &str = include_str!("../../constants/constants.json");
const LEAN: &str = include_str!("../../Lean/Constants/SI.lean");
const COQ: &str = include_str!("../../Coq/Constants/SI.v");
const AGDA: &str = include_str!("../../Agda/Constants/SI.agda");
const HASKELL: &str = include_str!("../../Haskell/UMST/Constants/SI.hs");

/// One density under test: its row id, the pinned runtime constant, the authority key and the unit
/// mass that authority states, in kg m⁻³.
struct Case {
    id: &'static str,
    pinned: f64,
    authority: &'static str,
    cited_kg_per_m3: u64,
}

fn cases() -> [Case; 2] {
    [
        Case {
            id: "structuralSteelDensity",
            pinned: STRUCTURAL_STEEL_DENSITY,
            authority: "EN1993-1-2",
            cited_kg_per_m3: 7850,
        },
        Case {
            id: "aluminiumAlloyDensity",
            pinned: ALUMINIUM_ALLOY_DENSITY,
            authority: "EN1999-1-1",
            cited_kg_per_m3: 2700,
        },
    ]
}

/// The text of the JSON string that starts at the head of `rest` (just after its opening quote),
/// up to its closing quote; a backslash escapes the next character. `None` when it never closes.
fn json_string_body(rest: &str) -> Option<&str> {
    let mut escaped = false;
    for (i, c) in rest.char_indices() {
        if escaped {
            escaped = false;
        } else if c == '\\' {
            escaped = true;
        } else if c == '"' {
            return Some(&rest[..i]);
        }
    }
    None
}

/// The string value of `"key": "…"` inside `object`. `None` when the key is absent.
fn string_field<'a>(object: &'a str, key: &str) -> Option<&'a str> {
    let opening = format!("\"{key}\": \"");
    let start = object.find(&opening)? + opening.len();
    json_string_body(&object[start..])
}

/// The source row `id`: the text of its JSON object, from its `"id"` field to its closing brace.
fn source_row(id: &str) -> Option<&'static str> {
    let start = SOURCE.find(&format!("\"id\": \"{id}\""))?;
    let rest = &SOURCE[start..];
    let end = rest.find('}')?;
    Some(&rest[..end])
}

/// The exact rational `num / den` of a source row, as unsigned integers.
fn source_rational(row: &str) -> Option<(u64, u64)> {
    let num = string_field(row, "num")?.parse().ok()?;
    let den = string_field(row, "den")?.parse().ok()?;
    Some((num, den))
}

/// The nearest `f64` to `num / den`; `None` for a zero denominator. Both integers of these rows lie
/// below 2⁵³, so each cast is exact and the quotient is the correctly rounded value.
fn nearest_f64(num: u64, den: u64) -> Option<f64> {
    if den == 0 {
        None
    } else {
        Some(num as f64 / den as f64)
    }
}

/// The one `ROWS` entry with this id. `None` when there is none or more than one.
fn runtime_row(id: &str) -> Option<&'static Row> {
    let mut matching = ROWS.iter().filter(|r| r.id == id);
    let first = matching.next()?;
    if matching.next().is_some() {
        None
    } else {
        Some(first)
    }
}

/// The digits at the head of `text` as an integer, with the text after them.
fn leading_integer(text: &str) -> Option<(u64, &str)> {
    let end = text
        .char_indices()
        .find(|(_, c)| !c.is_ascii_digit())
        .map_or(text.len(), |(i, _)| i);
    let value = text[..end].parse().ok()?;
    Some((value, &text[end..]))
}

/// The text after `opening` on the one line of `file` that starts with it.
fn after_line_start<'a>(file: &'a str, opening: &str) -> Option<&'a str> {
    let mut lines = file.lines().filter_map(|l| l.strip_prefix(opening));
    let first = lines.next()?;
    if lines.next().is_some() {
        None
    } else {
        Some(first)
    }
}

/// Lean: `def <id> : ℚ := (<num> : ℚ)`, an integer rational.
fn lean_rational(id: &str) -> Option<(u64, u64)> {
    let rest = after_line_start(LEAN, &format!("def {id} : ℚ := ("))?;
    let (num, rest) = leading_integer(rest)?;
    (rest == " : ℚ)").then_some((num, 1))
}

/// Coq: `Definition <id> : Q := (Qmake <num> <den>).`
fn coq_rational(id: &str) -> Option<(u64, u64)> {
    let rest = after_line_start(COQ, &format!("Definition {id} : Q := (Qmake "))?;
    let (num, rest) = leading_integer(rest)?;
    let (den, rest) = leading_integer(rest.strip_prefix(' ')?)?;
    (rest == ").").then_some((num, den))
}

/// Agda: `<id> = (mkℚᵘ (+ <num>) <den − 1>)`; `mkℚᵘ` stores the denominator less one.
fn agda_rational(id: &str) -> Option<(u64, u64)> {
    let rest = after_line_start(AGDA, &format!("{id} = (mkℚᵘ (+ "))?;
    let (num, rest) = leading_integer(rest)?;
    let (den_less_one, rest) = leading_integer(rest.strip_prefix(") ")?)?;
    let den = den_less_one.checked_add(1)?;
    (rest == ")").then_some((num, den))
}

/// Haskell: `<id> = <num> % <den>`.
fn haskell_rational(id: &str) -> Option<(u64, u64)> {
    let rest = after_line_start(HASKELL, &format!("{id} = "))?;
    let (num, rest) = leading_integer(rest)?;
    let (den, rest) = leading_integer(rest.strip_prefix(" % ")?)?;
    rest.is_empty().then_some((num, den))
}

#[test]
fn runtime_densities_equal_the_constants_source() {
    for case in cases() {
        let source = source_row(case.id).expect("source row");
        let (num, den) = source_rational(source).expect("source rational");
        let from_source = nearest_f64(num, den).expect("non-zero denominator");
        let row = runtime_row(case.id).expect("exactly one runtime row");
        // the pinned constant and the registry row both carry the source value, bit for bit
        assert_eq!(
            case.pinned.to_bits(),
            from_source.to_bits(),
            "{}: pinned constant against constants.json",
            case.id
        );
        assert_eq!(
            row.value.to_bits(),
            from_source.to_bits(),
            "{}: ROWS value against constants.json",
            case.id
        );
        assert_eq!(row.exact_num.parse::<u64>().ok(), Some(num), "{}", case.id);
        assert_eq!(row.exact_den.parse::<u64>().ok(), Some(den), "{}", case.id);
        // provenance and unit follow the source row
        assert_eq!(string_field(source, "status"), Some("cited"), "{}", case.id);
        assert_eq!(row.kind, Kind::Cited, "{}", case.id);
        assert_eq!(string_field(source, "unit"), Some(row.unit), "{}", case.id);
        // the source states no spread (it names the absence), and the runtime row carries none
        assert!(
            string_field(source, "uncertainty_absent").is_some_and(|reason| !reason.is_empty()),
            "{}: the source names its absent uncertainty",
            case.id
        );
        assert!(
            row.uncertainty.is_none(),
            "{}: no runtime uncertainty",
            case.id
        );
        // mass admissibility: a density is finite and positive
        assert!(
            from_source.is_finite() && from_source > 0.0,
            "{}: {from_source}",
            case.id
        );
    }
}

#[test]
fn the_four_proof_languages_carry_the_source_rational() {
    for case in cases() {
        let source = source_row(case.id).expect("source row");
        let expected = source_rational(source);
        assert!(expected.is_some(), "{}: source rational", case.id);
        assert_eq!(lean_rational(case.id), expected, "{}: Lean", case.id);
        assert_eq!(coq_rational(case.id), expected, "{}: Coq", case.id);
        assert_eq!(agda_rational(case.id), expected, "{}: Agda", case.id);
        assert_eq!(haskell_rational(case.id), expected, "{}: Haskell", case.id);
    }
}

#[test]
fn the_source_rows_state_the_unit_mass_their_authority_text_states() {
    for case in cases() {
        let source = source_row(case.id).expect("source row");
        // the row names the authority and carries the value the standard states
        assert_eq!(
            string_field(source, "authority"),
            Some(case.authority),
            "{}",
            case.id
        );
        assert_eq!(
            source_rational(source),
            Some((case.cited_kg_per_m3, 1)),
            "{}: source value against the cited unit mass",
            case.id
        );
        // the authority entry of the same table states that number with its unit: its text, with
        // the digit-group spaces removed, contains `<value>kg/m`
        let text = string_field(SOURCE, case.authority).expect("authority text");
        let compact: String = text.chars().filter(|c| !c.is_whitespace()).collect();
        let stated = format!("{}kg/m", case.cited_kg_per_m3);
        assert!(
            compact.contains(&stated),
            "{}: authority {} states {stated}",
            case.id,
            case.authority
        );
    }
}
