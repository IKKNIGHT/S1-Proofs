#!/usr/bin/env bash
# Prints the GitHub Release tag for the Mathlib cache matching this checkout, e.g.
#   mathlib-cache-v4.36.0-fc4f59e577fe
# With --mathlib-rev, prints the full pinned Mathlib commit instead.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
rev=$(python3 -c 'import json,sys; m=json.load(open(sys.argv[1])); print(next(p["rev"] for p in m["packages"] if p["name"]=="mathlib"))' "$root/lake-manifest.json")
if [ "${1:-}" = "--mathlib-rev" ]; then echo "$rev"; exit 0; fi
toolchain=$(sed 's/.*://' "$root/lean-toolchain" | tr -d '[:space:]')
echo "mathlib-cache-${toolchain}-${rev:0:12}"
