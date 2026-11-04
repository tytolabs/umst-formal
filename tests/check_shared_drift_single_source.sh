#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
# SPDX-License-Identifier: Apache-2.0
# The single-source file check of scripts/check_shared_lean_drift.sh on fixture trees: it passes when the sibling holds
# no copy and umst-formal holds the file, and fails on a sibling copy or a missing owner file.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
CHECK_SHARED_DRIFT_LIB=1 source "$HERE/../scripts/check_shared_lean_drift.sh"
set +e
FIX="$(mktemp -d)"
trap 'rm -r "$FIX"' EXIT
mkdir -p "$FIX/owner/Coq/Constants" "$FIX/sibling/Coq/Constants" "$FIX/sibling/superseded/Coq/Constants"
echo "owner" > "$FIX/owner/Coq/Constants/SI.v"
echo "kept" > "$FIX/sibling/superseded/Coq/Constants/SI.v"
fails=0
expect() { # expect <0|1> <case> <owner> <sibling>
  single_source_file_check "$3" "$4" Coq/Constants/SI.v >/dev/null 2>&1
  local got=$?
  if [[ "$got" -ne "$1" ]]; then echo "FAIL $2: exit $got, expected $1"; fails=$((fails + 1)); else echo "ok $2"; fi
}
expect 0 "the sibling imports the file and has no copy" "$FIX/owner" "$FIX/sibling"
cp "$FIX/owner/Coq/Constants/SI.v" "$FIX/sibling/Coq/Constants/SI.v"
expect 1 "a sibling copy is refused" "$FIX/owner" "$FIX/sibling"
rm "$FIX/sibling/Coq/Constants/SI.v"
mkdir -p "$FIX/empty_owner"
expect 1 "a missing owner file is refused" "$FIX/empty_owner" "$FIX/sibling"
if [[ "$fails" -ne 0 ]]; then echo "$fails case(s) failed"; exit 1; fi
echo "3 passed"
