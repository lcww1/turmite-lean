#!/bin/sh
set -eu
cd "$(dirname "$0")"
src=$PWD
tmp=$(mktemp -d "${TMPDIR:-/tmp}/Closure.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
cp *.py Core.lean Proof.lean Closing.lean lakefile.toml lean-toolchain "$tmp/"
cd "$tmp"
unset PYTHONOPTIMIZE LEAN_PATH
python3 -B generate.py
python3 -B runs.py >runs.log
cmp runs.log "$src/runs.log"
for f in FaceA FaceD;do cmp "$f.lean" "$src/$f.lean";done
export LEAN_NUM_THREADS=6
lean --version
lake build >lake.log 2>&1 || { tail -50 lake.log;exit 1; }
cat lake.log
if grep -Eq 'sorryAx|ofReduceBool|ofReduceNat|Lean.trustCompiler' lake.log; then exit 1; fi
grep -q "Opposite.impossible.*Quot.sound" lake.log
