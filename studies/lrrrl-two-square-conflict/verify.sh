#!/bin/sh
set -eu
cd "$(dirname "$0")"
src=$PWD
tmp=$(mktemp -d "${TMPDIR:-/tmp}/pair.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
cp generate.py Core.lean Conflict.lean Average.lean lean-toolchain lakefile.toml "$tmp/"
cd "$tmp"
unset PYTHONOPTIMIZE LEAN_PATH
python3 -B generate.py >counts.log
for f in counts.log *.lean;do cmp "$f" "$src/$f";done
lean --version
lake build >build.log 2>&1 || { tail -30 build.log;exit 1; }
cat build.log
if grep -Eq 'sorryAx|ofReduceBool|ofReduceNat|Lean.trustCompiler' build.log; then exit 1; fi
for t in conflict noLinearGap; do grep -q "Pair.$t.*Quot.sound" build.log; done
