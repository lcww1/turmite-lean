#!/bin/sh
set -eu
cd "$(dirname "$0")"
src=$PWD
tmp=$(mktemp -d "${TMPDIR:-/tmp}/four.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
cp generate.py data.py Core.lean Model.lean Grid.lean Primal.lean Pools.lean Residual.lean Bound*.lean Optimal.lean lean-toolchain lakefile.toml verify.sh "$tmp/"
cd "$tmp"
unset PYTHONOPTIMIZE LEAN_PATH
python3 -B generate.py
for f in *.lean;do cmp "$f" "$src/$f";done
lean --version
lake build >build.log 2>&1 || { tail -30 build.log;exit 1; }
cat build.log
if grep -Eq 'sorryAx|ofReduceBool|ofReduceNat|Lean.trustCompiler' build.log; then exit 1; fi
for t in obstruction optimal sharp; do grep -q "Four.$t.*Quot.sound" build.log; done
