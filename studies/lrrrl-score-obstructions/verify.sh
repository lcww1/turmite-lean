#!/bin/sh
set -eu
cd "$(dirname "$0")"
src=$PWD
tmp=$(mktemp -d "${TMPDIR:-/tmp}/scores.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
cp *.py Core.lean Small.lean Links.lean Five.lean Three.lean Witness.lean Minimal.lean lean-toolchain lakefile.toml "$tmp/"
cd "$tmp"
unset PYTHONOPTIMIZE LEAN_PATH
for p in generate direct small deletions;do
    python3 -B "$p.py" >"$p.log"
    cmp "$p.log" "$src/$p.log"
done
for f in *.lean;do cmp "$f" "$src/$f";done
echo "Compared $(ls *.lean | wc -l | tr -d ' ') Lean sources"
if [ "${1:-clean}" = reuse ];then cd "$src";fi
export LEAN_NUM_THREADS=8
lean --version
lake build >"$tmp/recheck.log" 2>&1 || { tail -50 "$tmp/recheck.log";exit 1; }
cat "$tmp/recheck.log"
if grep -Eq 'sorryAx|ofReduceBool|ofReduceNat|Lean.trustCompiler' "$tmp/recheck.log"; then exit 1; fi
for thm in supply demand impossible eightOfNine allNine minimal;do
    grep -q "Five.$thm.*Quot.sound" "$tmp/recheck.log"
done
