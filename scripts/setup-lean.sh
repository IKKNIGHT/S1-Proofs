#!/usr/bin/env bash
# Sets up Lean + a prebuilt Mathlib without cache.mathlib.org or reservoir,
# using only github.com downloads. Takes a few minutes instead of ~45.
#
#   scripts/setup-lean.sh            # toolchain + Mathlib cache
#   CACHE_REPO=owner/repo scripts/setup-lean.sh
#
# 1. Lean toolchain: downloaded from the leanprover/lean4 GitHub release named in
#    lean-toolchain, unpacked under ~/.lean-toolchains, and linked into elan if elan exists.
# 2. Mathlib: .lake/packages from this repo's "mathlib-cache-..." release
#    (published by .github/workflows/mathlib-cache.yml), checked against SHA256SUMS.
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
CACHE_REPO=${CACHE_REPO:-IKKNIGHT/S1-Proofs}
curl_get() { curl -fSL --retry 5 --retry-delay 3 --retry-all-errors "$@"; }

# ---------- 1. toolchain ----------
toolchain_name=$(tr -d '[:space:]' < lean-toolchain)        # leanprover/lean4:v4.36.0
ver=${toolchain_name##*:v}                                   # 4.36.0
case "$(uname -m)" in
  x86_64)  asset="lean-${ver}-linux" ;;
  aarch64|arm64) asset="lean-${ver}-linux_aarch64" ;;
  *) echo "unsupported arch $(uname -m)"; exit 1 ;;
esac
tc_dir="$HOME/.lean-toolchains/$asset"
if [ ! -x "$tc_dir/bin/lake" ]; then
  echo "==> Downloading Lean $ver"
  mkdir -p "$HOME/.lean-toolchains"
  tmpzip=$(mktemp --suffix=.zip)
  curl_get -o "$tmpzip" "https://github.com/leanprover/lean4/releases/download/v${ver}/${asset}.zip"
  unzip -q -o "$tmpzip" -d "$HOME/.lean-toolchains"
  rm -f "$tmpzip"
  chmod +x "$tc_dir"/bin/*
fi
if command -v elan >/dev/null 2>&1; then
  elan toolchain link "$toolchain_name" "$tc_dir" >/dev/null 2>&1 || true
  LAKE=lake
else
  export PATH="$tc_dir/bin:$PATH"
  LAKE="$tc_dir/bin/lake"
fi
echo "==> $("$LAKE" --version)"

# ---------- 2. Mathlib cache ----------
if [ -d .lake/packages/mathlib ] && "$LAKE" build --no-build Mathlib >/dev/null 2>&1; then
  echo "==> Prebuilt Mathlib already in place."
else
  tag=$(scripts/cache-tag.sh)
  base="https://github.com/${CACHE_REPO}/releases/download/${tag}"
  dl=$(mktemp -d)
  trap 'rm -rf "$dl"' EXIT
  echo "==> Downloading Mathlib cache $tag from $CACHE_REPO"
  if ! curl -fsSL -o "$dl/SHA256SUMS" "$base/SHA256SUMS"; then
    echo "No release $tag in $CACHE_REPO. Run the 'Mathlib cache' workflow (Actions tab) for this Mathlib version first."
    exit 1
  fi
  parts=$(awk '{print $2}' "$dl/SHA256SUMS" | sort)
  for p in $parts; do curl_get -o "$dl/$p" "$base/$p"; done
  (cd "$dl" && sha256sum -c --quiet SHA256SUMS)
  echo "==> Unpacking"
  rm -rf .lake/packages
  mkdir -p .lake
  if command -v zstd >/dev/null 2>&1 || { [ "$(id -u)" = 0 ] && apt-get install -y -qq zstd >/dev/null 2>&1; }; then
    (cd "$dl" && cat $parts) | zstd -d -q | tar --no-same-owner -xf -
  else
    python3 -c 'import zstandard' 2>/dev/null || python3 -m pip install -q --user zstandard
    (cd "$dl" && cat $parts) | python3 -c '
import sys, zstandard
zstandard.ZstdDecompressor().copy_stream(sys.stdin.buffer, sys.stdout.buffer)' | tar --no-same-owner -xf -
  fi
  echo "==> Checking that nothing in Mathlib needs rebuilding"
  "$LAKE" build --no-build Mathlib
fi

echo
echo "Done. Build the project with:  $LAKE build"
command -v elan >/dev/null 2>&1 || echo "(Add Lean to PATH in new shells:  export PATH=\"$tc_dir/bin:\$PATH\")"
