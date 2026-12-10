// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0
//! Verification of the structural steel and aluminium alloy mass density constants
//! (`CONSTANTS-STEEL-ALUMINIUM-DENSITY`): both constants are read from `umst_constants`,
//! match their cited Eurocode values (`EN 1993-1-2:2005` clause 3.4.1.2 `7850 kg m⁻³` and
//! `EN 1999-1-1:2007` clause 3.2.5(1) `2700 kg m⁻³`), and carry exact rational rows in `ROWS`.

use umst_constants::{ALUMINIUM_ALLOY_DENSITY, Kind, ROWS, STRUCTURAL_STEEL_DENSITY};

#[test]
fn structural_steel_density_matches_en_1993_1_2_and_row() {
    assert_eq!(STRUCTURAL_STEEL_DENSITY.to_bits(), 7850.0_f64.to_bits());
    let matching: Vec<_> = ROWS
        .iter()
        .filter(|r| r.id == "structuralSteelDensity")
        .collect();
    assert_eq!(matching.len(), 1);
    let row = matching[0];
    assert_eq!(row.kind, Kind::Cited);
    assert_eq!(row.unit, "kg m⁻³");
    assert_eq!(row.exact_num, "7850");
    assert_eq!(row.exact_den, "1");
    assert_eq!(row.value.to_bits(), STRUCTURAL_STEEL_DENSITY.to_bits());
    assert!(row.uncertainty.is_none());
}

#[test]
fn aluminium_alloy_density_matches_en_1999_1_1_and_row() {
    assert_eq!(ALUMINIUM_ALLOY_DENSITY.to_bits(), 2700.0_f64.to_bits());
    let matching: Vec<_> = ROWS
        .iter()
        .filter(|r| r.id == "aluminiumAlloyDensity")
        .collect();
    assert_eq!(matching.len(), 1);
    let row = matching[0];
    assert_eq!(row.kind, Kind::Cited);
    assert_eq!(row.unit, "kg m⁻³");
    assert_eq!(row.exact_num, "2700");
    assert_eq!(row.exact_den, "1");
    assert_eq!(row.value.to_bits(), ALUMINIUM_ALLOY_DENSITY.to_bits());
    assert!(row.uncertainty.is_none());
}
