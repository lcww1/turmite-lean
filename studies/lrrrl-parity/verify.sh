#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cp Model.lean Accounting.lean Block.lean Masks.lean Rules.lean Sound.lean \
   Upper.lean Lower.lean Parity.lean lakefile.toml lean-toolchain generate.py "$build/"
cd "$build"
unset LEAN_PATH
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
python3 -B generate.py
lake build
