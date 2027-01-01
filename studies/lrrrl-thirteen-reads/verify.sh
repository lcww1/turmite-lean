#!/bin/sh
set -eu
cd "$(dirname "$0")"
if command -v sha256sum >/dev/null 2>&1; then
  sha256sum -c SHA256SUMS
else
  shasum -a 256 -c SHA256SUMS
fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/thirteen.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
"${CXX:-c++}" -O3 -std=c++17 -Wall -Wextra check.cpp -o "$tmp/check"
"$tmp/check" pairs.txt sides.i32
if [ "${1:-}" = "--lean" ]; then
  lean Thirteen.lean
fi
