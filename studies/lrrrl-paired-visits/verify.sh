#!/bin/sh
set -eu
cd "$(dirname "$0")"
src=$PWD
tmp=$(mktemp -d "${TMPDIR:-/tmp}/paired.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
cp generate.py Core.lean Lower.lean Sharp.lean Balance.lean lakefile.toml lean-toolchain "$tmp/"
cd "$tmp"
unset PYTHONOPTIMIZE LEAN_PATH
python3 -B generate.py
for f in Table.lean Certificate.lean Check*.lean;do cmp "$f" "$src/$f";done
export LEAN_NUM_THREADS=6
lean --version
lake build >lake.log 2>&1 || { tail -50 lake.log;exit 1; }
cat lake.log
if grep -Eq 'sorryAx|ofReduceBool|ofReduceNat|Lean.trustCompiler' lake.log; then exit 1; fi
for thm in sharp balance neighbors patch;do grep -q "PairLaw.$thm.*Quot.sound" lake.log;done
