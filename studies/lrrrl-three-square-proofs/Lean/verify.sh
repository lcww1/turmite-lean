#!/bin/sh
set -eu
cd "$(dirname "$0")"
src=$PWD
tmp=$(mktemp -d "${TMPDIR:-/tmp}/VisitSix.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
cp *.py Core.lean Six.lean lakefile.toml lean-toolchain "$tmp/"
cd "$tmp"
unset PYTHONOPTIMIZE LEAN_PATH
python3 -B cross.py
python3 -B generate.py
for f in FaceA FaceB FaceD;do cmp "$f.lean" "$src/$f.lean";done
export LEAN_NUM_THREADS=4
lean --version
lake build >lake.log 2>&1 || { tail -50 lake.log;exit 1; }
cat lake.log
if grep -Eq 'sorryAx|ofReduceBool|ofReduceNat|Lean.trustCompiler' lake.log; then exit 1; fi
grep -q "Six.sixVisits.*propext, Quot.sound" lake.log
