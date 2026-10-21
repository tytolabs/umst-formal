#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
# SPDX-License-Identifier: MIT
# One-shot local gate for science-cartridge branch (mirrors umst-formal lean.yml + drift).
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

echo "== lake build UMST =="
(cd Lean && lake build UMST)

echo "== check_lean_sorry =="
bash scripts/check_lean_sorry.sh

echo "== lean axioms (formal-parity) =="
cargo run --offline --locked -q --manifest-path Cargo.toml -p formal-parity -- lean-axioms

echo "== lean_declaration_stats snapshot =="
python3 scripts/lean_declaration_stats.py --verify-snapshot scripts/expected_lean_declaration_snapshot.json

echo "== check_print_axioms =="
bash scripts/check_print_axioms.sh

echo "== Agda Core/Concrete/Compat =="
make -C Agda check

echo "== Coq Core/Concrete/Compat =="
make -C Coq all

echo "== Haskell Compat shim + QuickCheck =="
(cd Haskell && cabal test umst-properties --test-show-details=streaming)

if [[ -d "${UMST_FORMAL_SIBLING_DIR:-$ROOT/../umst-formal-double-slit}/Lean" ]]; then
  echo "== check_shared_lean_drift =="
  UMST_FORMAL_SIBLING_DIR="${UMST_FORMAL_SIBLING_DIR:-$ROOT/../umst-formal-double-slit}" \
    bash scripts/check_shared_lean_drift.sh
else
  echo "SKIP: sibling umst-formal-double-slit not found"
fi

WORKSPACE_ROOT="$(cd "$ROOT/.." && pwd)"
if [[ -d "$WORKSPACE_ROOT/umst-concrete-cartridge" ]]; then
  echo "== formal anchor resolve (workspace) =="
  cargo run --offline --locked -q --manifest-path Cargo.toml -p formal-parity -- anchor-resolve --workspace "$WORKSPACE_ROOT"
fi
if [[ -f "$WORKSPACE_ROOT/scripts/check_invariant_manifest.py" ]]; then
  echo "== check_invariant_manifest =="
  (cd "$WORKSPACE_ROOT" && python3 scripts/check_invariant_manifest.py)
fi

echo "verify_science_cartridge: OK"
