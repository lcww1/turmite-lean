#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp Model.lean Fifth.lean Pair.lean Witness.lean Other.lean lakefile.toml lean-toolchain generate.py base.py "$tmp"
export LEAN_PATH="$tmp"
(
  cd "$tmp"
  lean --version
  python3 -B generate.py
)
cmp Table.lean "$tmp/Table.lean"
cmp Checked.lean "$tmp/Checked.lean"
cd "$tmp"
unset LEAN_PATH
lake build
