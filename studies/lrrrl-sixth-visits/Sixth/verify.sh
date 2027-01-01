#!/bin/sh
set -eu
cd "$(dirname "$0")"
src=$PWD
tmp=$(mktemp -d "${TMPDIR:-/tmp}/Sixth.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
cp *.py Core.lean Sixth.lean lakefile.toml lean-toolchain "$tmp/"
cd "$tmp"
unset PYTHONOPTIMIZE LEAN_PATH
python3 -B direct.py
python3 -B generate.py
for f in *.lean;do cmp "$f" "$src/$f";done
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-6}
lean --version
lake build >lake.log 2>&1 || { tail -60 lake.log;exit 1; }
cat lake.log
if grep -Eq 'sorryAx|ofReduceBool|ofReduceNat|Lean.trustCompiler' lake.log; then exit 1; fi
grep -q "Sixth.impossible.*Quot.sound" lake.log
