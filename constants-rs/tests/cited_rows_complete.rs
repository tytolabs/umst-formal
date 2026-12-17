// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0

//! Verification of cited constant rows (`STEEL-HARDENING-CONSTANTS-CITED-IN-THE-REGISTRY`):
//! - every `status == "cited"` row in `constants/constants.json` carries a non-empty `authority`
//!   present in `authorities`, a non-empty `unit`, and exact rational `num`/`den`;
//! - all six steel hardening constants and the passive hardening-modulus non-negativity bound
//!   are exposed as `umst_constants` consts matching their `constants.json` values;
//! - removing the `authority` citation field from a cited row is refused with a typed error.

use std::collections::BTreeSet;
use std::path::PathBuf;

use umst_constants::{
    Kind, BOUNDS, ROWS, STEEL_ARMSTRONG_FREDERICK_MODULUS, STEEL_ARMSTRONG_FREDERICK_RECALL,
    STEEL_HALL_PETCH_FRICTION_STRESS, STEEL_HALL_PETCH_SLOPE, STEEL_KOCKS_MECKING_RECOVERY,
    STEEL_KOCKS_MECKING_STORAGE,
};

#[derive(Debug, PartialEq, Eq)]
enum CitedRowRefuse {
    MissingAuthority { id: String },
    UnknownAuthority { id: String, authority: String },
    MissingUnit { id: String },
    MissingExactRational { id: String },
}

fn constants_json_path() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("constants")
        .join("constants.json")
}

/// Extract top-level keys of the `"authorities"` object from `constants.json`.
fn parse_authority_keys(json: &str) -> BTreeSet<String> {
    let mut keys = BTreeSet::new();
    let Some(start) = json.find("\"authorities\"") else {
        return keys;
    };
    let rest = &json[start..];
    let Some(brace) = rest.find('{') else {
        return keys;
    };
    let mut depth = 0usize;
    let mut in_str = false;
    let mut escape = false;
    let mut buf = String::new();
    let mut expecting_key = false;
    for ch in rest[brace..].chars() {
        if in_str {
            if escape {
                escape = false;
                buf.push(ch);
            } else if ch == '\\' {
                escape = true;
            } else if ch == '"' {
                in_str = false;
                if expecting_key && depth == 1 {
                    keys.insert(buf.clone());
                    expecting_key = false;
                }
                buf.clear();
            } else {
                buf.push(ch);
            }
            continue;
        }
        match ch {
            '{' => {
                depth += 1;
                if depth == 1 {
                    expecting_key = true;
                }
            }
            '}' => {
                depth -= 1;
                if depth == 0 {
                    break;
                }
            }
            ',' if depth == 1 => expecting_key = true,
            '"' => in_str = true,
            _ => {}
        }
    }
    keys
}

/// Extract individual object slices inside the `"constants": [ ... ]` array.
fn parse_constant_objects(json: &str) -> Vec<&str> {
    let Some(start) = json.find("\"constants\"") else {
        return Vec::new();
    };
    let rest = &json[start..];
    let Some(arr_start) = rest.find('[') else {
        return Vec::new();
    };
    let body = &rest[arr_start + 1..];
    let mut objs = Vec::new();
    let mut depth = 0usize;
    let mut in_str = false;
    let mut escape = false;
    let mut obj_start = None;
    for (i, ch) in body.char_indices() {
        if in_str {
            if escape {
                escape = false;
            } else if ch == '\\' {
                escape = true;
            } else if ch == '"' {
                in_str = false;
            }
            continue;
        }
        match ch {
            '"' => in_str = true,
            '{' => {
                if depth == 0 {
                    obj_start = Some(i);
                }
                depth += 1;
            }
            '}' => {
                depth -= 1;
                if depth == 0 {
                    if let Some(s) = obj_start.take() {
                        objs.push(&body[s..=i]);
                    }
                }
            }
            ']' if depth == 0 => break,
            _ => {}
        }
    }
    objs
}

fn json_string_field<'a>(obj: &'a str, key: &str) -> Option<&'a str> {
    let needle = format!("\"{key}\"");
    let pos = obj.find(&needle)?;
    let after_key = &obj[pos + needle.len()..];
    let colon = after_key.find(':')?;
    let after_colon = after_key[colon + 1..].trim_start();
    let rest = after_colon.strip_prefix('"')?;
    let mut escape = false;
    for (i, ch) in rest.char_indices() {
        if escape {
            escape = false;
            continue;
        }
        if ch == '\\' {
            escape = true;
            continue;
        }
        if ch == '"' {
            return Some(&rest[..i]);
        }
    }
    None
}

fn validate_cited_object(
    obj: &str,
    authorities: &BTreeSet<String>,
) -> Result<bool, CitedRowRefuse> {
    let id = match json_string_field(obj, "id") {
        Some(v) => v.to_owned(),
        None => String::new(),
    };
    if json_string_field(obj, "status") != Some("cited") {
        return Ok(false);
    }
    let authority = match json_string_field(obj, "authority") {
        Some(v) if !v.trim().is_empty() => v,
        _ => return Err(CitedRowRefuse::MissingAuthority { id }),
    };
    if !authorities.contains(authority) {
        return Err(CitedRowRefuse::UnknownAuthority {
            id,
            authority: authority.to_owned(),
        });
    }
    match json_string_field(obj, "unit") {
        Some(u) if !u.trim().is_empty() => {}
        _ => return Err(CitedRowRefuse::MissingUnit { id }),
    }
    match (json_string_field(obj, "num"), json_string_field(obj, "den")) {
        (Some(n), Some(d)) if !n.trim().is_empty() && !d.trim().is_empty() => {}
        _ => return Err(CitedRowRefuse::MissingExactRational { id }),
    }
    Ok(true)
}

#[test]
fn cited_rows_complete_and_steel_hardening_consts_exposed() {
    let raw = std::fs::read_to_string(constants_json_path()).expect("read constants.json");
    let authorities = parse_authority_keys(&raw);
    for auth in [
        "Hall1951",
        "Petch1953",
        "KocksMecking2003",
        "ArmstrongFrederick1966",
    ] {
        assert!(
            authorities.contains(auth),
            "missing required steel hardening authority {auth}"
        );
    }

    let objects = parse_constant_objects(&raw);
    assert!(!objects.is_empty(), "constants.json must contain rows");

    let mut cited_count = 0usize;
    for obj in &objects {
        if validate_cited_object(obj, &authorities).expect("every cited row must be complete") {
            cited_count += 1;
        }
    }
    assert!(
        cited_count >= 6,
        "expected >= 6 cited rows, got {cited_count}"
    );

    // Verify all 6 new steel hardening rows exist in ROWS as Kind::Cited with stated uncertainty
    // and match their generated pub const values.
    let expected: &[(&str, f64)] = &[
        (
            "steelHallPetchFrictionStress",
            STEEL_HALL_PETCH_FRICTION_STRESS,
        ),
        ("steelHallPetchSlope", STEEL_HALL_PETCH_SLOPE),
        ("steelKocksMeckingStorage", STEEL_KOCKS_MECKING_STORAGE),
        ("steelKocksMeckingRecovery", STEEL_KOCKS_MECKING_RECOVERY),
        (
            "steelArmstrongFrederickModulus",
            STEEL_ARMSTRONG_FREDERICK_MODULUS,
        ),
        (
            "steelArmstrongFrederickRecall",
            STEEL_ARMSTRONG_FREDERICK_RECALL,
        ),
    ];
    for &(id, const_val) in expected {
        let row = ROWS
            .iter()
            .find(|r| r.id == id)
            .unwrap_or_else(|| panic!("missing generated Row for {id}"));
        assert_eq!(row.kind, Kind::Cited, "{id} must be Kind::Cited");
        assert_eq!(row.value, const_val, "{id} const must equal Row.value");
        assert!(
            row.uncertainty.is_some(),
            "{id} must carry its stated standard uncertainty"
        );
    }

    // Verify the passive SecondLaw non-negativity bound on the hardening modulus via BOUNDS + ALL.
    let bound = BOUNDS
        .iter()
        .find(|b| b.id == "steelHardeningModulusNonneg")
        .expect("BOUNDS must include steelHardeningModulusNonneg");
    let af_row = ROWS
        .iter()
        .find(|r| r.id == "steelArmstrongFrederickModulus")
        .expect("ROWS must include steelArmstrongFrederickModulus");
    assert!(bound.admits(af_row.value));
    assert!(bound.admits(0.0));
    assert!(!bound.admits(-1.0));
}

#[test]
fn cited_row_with_citation_removed_is_refused() {
    let raw = std::fs::read_to_string(constants_json_path()).expect("read constants.json");
    let authorities = parse_authority_keys(&raw);
    let objects = parse_constant_objects(&raw);
    let hall_obj = objects
        .iter()
        .copied()
        .find(|o| json_string_field(o, "id") == Some("steelHallPetchFrictionStress"))
        .expect("steelHallPetchFrictionStress row present");

    // Strip the authority field from the row copy and confirm refusal.
    let stripped = hall_obj.replace("\"authority\": \"Hall1951\",", "");
    assert_ne!(stripped, hall_obj, "authority field must be stripped");
    assert_eq!(
        validate_cited_object(&stripped, &authorities),
        Err(CitedRowRefuse::MissingAuthority {
            id: "steelHallPetchFrictionStress".to_owned()
        })
    );
}
