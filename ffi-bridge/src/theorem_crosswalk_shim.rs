// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: MIT
//
// L-6 crosswalk helpers for public `umst-math` git pins that predate
// `theorem_registry::crosswalk_stats` (W-62 @ ce9828e). Keep in sync with
// `umst-manifold/umst-math/src/theorem_registry.rs` until the pin advances.

use std::collections::HashSet;

use umst_math::constants::derivation::Derivation;
use umst_math::constants::registry::REGISTRY;

/// Maps theorem hints to constant `name`s (§14bis.h L-6 partial crosswalk).
pub const THEOREM_DERIVES_CONSTANT: &[(&str, &str)] = &[
    (
        "UMST.Formal.LandauerLaw::landauerBound",
        "landauer_floor_j_per_bit",
    ),
    (
        "UMST.Formal.LandauerLaw::uniformBinaryEntropy",
        "ln_two_eta_cog_denominator",
    ),
    (
        "UMST.Formal.Concrete.Gate::δMass_val",
        "gate_mass_tolerance_kg_m3",
    ),
    (
        "UMST.Formal.MedianConvergence::sqrt_window_warmup_is_admissible",
        "warmup_sample_threshold",
    ),
    (
        "UMST.Formal.Gate::transitionTolerance",
        "transition_tolerance",
    ),
];

/// Honest L-6 crosswalk coverage snapshot (operator / `:lcert` probe).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CrosswalkStats {
    pub map_rows: usize,
    pub mapped_constants: usize,
    pub derived_constant_rows: usize,
    pub covered_derived_rows: usize,
}

/// Compute partial crosswalk coverage (never claims full GREEN).
#[must_use]
pub fn crosswalk_stats() -> CrosswalkStats {
    let mapped: HashSet<&str> = THEOREM_DERIVES_CONSTANT.iter().map(|(_, c)| *c).collect();
    let derived: Vec<&str> = REGISTRY
        .iter()
        .filter(|r| matches!(r.derivation, Derivation::Theorem { .. }))
        .map(|r| r.name)
        .collect();
    let covered = derived.iter().filter(|n| mapped.contains(**n)).count();
    CrosswalkStats {
        map_rows: THEOREM_DERIVES_CONSTANT.len(),
        mapped_constants: mapped.len(),
        derived_constant_rows: derived.len(),
        covered_derived_rows: covered,
    }
}
