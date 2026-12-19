#!/usr/bin/env bash
# Run inside the pinned Lake environment. No network calls are made by this script.
set -euo pipefail
umask 077
cd "$(dirname "$0")"
case "${1:-}" in
  ""|--replay) ;;
  *) echo "Usage: lake env bash verify.sh [--replay]" >&2; exit 2 ;;
esac
out="$PWD/rerun"
mkdir -p "$out"
stage="$(mktemp -d)"
trap 'rm -rf -- "$stage"' EXIT
roots=(PrimeCoordinates CubeDimension ComplexInterval RowMax RowScore RowSelection SparseRank WeightedRank LocalDiscriminant FiniteTails)
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export LEAN_PATH="$stage:${LEAN_PATH:-}"
lean --version | tee "$out/version.txt"
grep -q 'version 4.33.1,' "$out/version.txt"
for mod in "${roots[@]}"; do
    echo "Checking $mod"
    lean -DwarningAsError=true -o "$stage/$mod.olean" "$mod.lean" 2>&1 | tee "$out/$mod.log"
done
lean -DwarningAsError=true Audit.lean 2>&1 | tee "$out/axioms.txt"
if [[ "${1:-}" == --replay ]]; then
    leanchecker -v "${roots[@]}" 2>&1 | tee "$out/replay.txt"
    python3 check_records.py "$out/axioms.txt" "$out/replay.txt"
else
    python3 check_records.py "$out/axioms.txt"
fi
