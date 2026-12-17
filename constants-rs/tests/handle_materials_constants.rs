// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0

//! Verification of cited handle-material constants (`CONSTANTS-HANDLE-MATERIALS`):
//! felt, skin (TPU membrane), elastomer (natural rubber), and carbon fibre constants
//! pinned in `umst-constants` from `constants/constants.json`.

use umst_constants::{Kind, ROWS};

#[test]
fn handle_material_constants_are_cited_with_exact_values_and_uncertainties() {
    let expected: [(&str, &str, f64); 4] = [
        (
            "handleFeltPorosity",
            "1",
            f64::from(82_u8) / f64::from(100_u8),
        ),
        ("handleSkinTpuShearModulus", "Pa", f64::from(12_000_000_u32)),
        (
            "handleElastomerNrShearModulus",
            "Pa",
            f64::from(400_000_u32),
        ),
        (
            "handleCarbonFibreAxialModulus",
            "Pa",
            f64::from(230_000_u32) * f64::from(1_000_000_u32),
        ),
    ];

    for (id, unit, value) in expected {
        let row = ROWS
            .iter()
            .find(|r| r.id == id)
            .unwrap_or_else(|| panic!("missing handle material constant {id} in ROWS"));
        assert_eq!(row.kind, Kind::Cited, "{id} must be Kind::Cited");
        assert_eq!(row.unit, unit, "{id} unit mismatch");
        assert_eq!(row.value, value, "{id} exact value mismatch");
        assert!(
            row.uncertainty.is_some(),
            "{id} must carry a stated standard uncertainty"
        );
    }
}
