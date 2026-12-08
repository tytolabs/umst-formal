// SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
// SPDX-License-Identifier: Apache-2.0

//! Tests for `FORMAL-PARITY-COVERAGE-EXCLUDES-PRIVATE-HELPERS`:
//! `private` non-axiom Lean declarations are internal proof steps excluded from
//! the public parity ledger, while `private axiom` and all public/protected
//! declarations remain strictly scanned and accounted for.

use formal_parity::coverage::{lean_declarations, DeclKind};

#[test]
fn private_non_axiom_helpers_are_excluded() {
    let src = r#"
private theorem helper_step : True := trivial
private lemma helper_lem : True := trivial
@[simp] private theorem attr_helper : True := trivial
private noncomputable def helper_prop : Prop := True
private abbrev helper_abbrev : Prop := True
private structure helper_struct : Prop where
  ok : True
private instance helper_inst : Inhabited Unit := ⟨()⟩
theorem public_law : True := trivial
protected theorem protected_law : True := trivial
def public_prop : Prop := True
"#;
    let decls = lean_declarations("Lean/Test.lean", src).expect("scanner must succeed");
    let names: Vec<(&str, DeclKind)> = decls.iter().map(|d| (d.name.as_str(), d.kind)).collect();
    assert_eq!(
        names,
        vec![
            ("public_law", DeclKind::Theorem),
            ("protected_law", DeclKind::Theorem),
            ("public_prop", DeclKind::DefProp),
        ]
    );
}

#[test]
fn private_axiom_is_never_excluded() {
    let src = r#"
private axiom hidden_escape_hatch : False
private theorem internal_step : True := trivial
"#;
    let decls = lean_declarations("Lean/Test.lean", src).expect("scanner must succeed");
    let names: Vec<(&str, DeclKind)> = decls.iter().map(|d| (d.name.as_str(), d.kind)).collect();
    assert_eq!(names, vec![("hidden_escape_hatch", DeclKind::Axiom)]);
}
