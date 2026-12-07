#!/usr/bin/env bash
# Regression test for scripts/cex2lean.py.
#  1. Regenerates Problems/Generated/*.lean from scripts/specs/*.toml and fails if they changed.
#  2. Generates the toy examples in scripts/specs/examples into a scratch dir and compiles them.
#  3. Checks that a non-counterexample is refused.
#  4. Builds the generated files plus Problems.Generated.SameStatements (generated
#     statements are the hand-written ones) and prints the axioms of each main theorem.
set -euo pipefail
cd "$(dirname "$0")/.."
for s in scripts/specs/*.toml; do
  b=$(basename "$s" .toml)
  python3 scripts/cex2lean.py "$s" -o "Problems/Generated/$b.lean" 2>/dev/null
done
git diff --exit-code -- Problems/Generated || { echo "generated files are stale"; exit 1; }

if python3 scripts/cex2lean.py scripts/specs/examples/path5_not_a_counterexample.toml >/dev/null 2>&1; then
  echo "FAIL: non-counterexample was accepted"; exit 1
fi

tmp=Problems/_cex2lean_test
mkdir -p "$tmp"; trap 'rm -rf "$tmp"' EXIT
for s in scripts/specs/examples/path6_*.toml; do
  b=$(basename "$s" .toml)
  python3 scripts/cex2lean.py "$s" -o "$tmp/$b.lean" 2>/dev/null
  echo "compiling example $b"
  lake env lean "$tmp/$b.lean" 2>&1 | grep -E "error" && exit 1 || true
done

mods=$(for f in Problems/Generated/*.lean; do echo "Problems.Generated.$(basename "$f" .lean)"; done)
lake build $mods
{
  for f in scripts/specs/*.toml; do echo "import Problems.Generated.$(basename "$f" .toml)"; done
  for f in scripts/specs/*.toml; do echo "#print axioms S1Proofs.Gen.$(basename "$f" .toml).not_conjecture"; done
} > "$tmp/Axioms.lean"
lake env lean "$tmp/Axioms.lean" 2>&1 | grep "depends on axioms" | tee "$tmp/ax.txt"
if grep -v "\[propext, Classical.choice, Quot.sound\]" "$tmp/ax.txt"; then echo "FAIL: unexpected axioms"; exit 1; fi
echo "all good"
