#!/bin/sh
set -eu
cd "$(dirname "$0")"
src=$PWD
tmp=$(mktemp -d "${TMPDIR:-/tmp}/stairs.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
cp ./*.py ./*.cpp ./*.h Base.txt reduced.txt lean-toolchain "$tmp/"
cd "$tmp"
python3 profiles.py
for p in raw literal trim open; do c++ -std=c++17 -O3 "$p.cpp" -o "./$p"; done
./raw 1 <ff >tuples 2>counts
./literal <ff >other 2>states
cmp tuples other
awk '{n+=$5}END{print "Identical square tuples",n; if(n!=2180627)exit 1}' counts
./trim <spec >alive 2>trim.log
cmp alive "$src/alive"
grep '^step' trim.log
python3 classify.py
cmp cycles.json "$src/cycles.json"
for f in attain/*.txt; do cmp "$f" "$src/$f";done
python3 makelean.py
cmp Stairs.lean "$src/Stairs.lean"
lean --version
lean -DwarningAsError=true Stairs.lean
./open <spec >cuts 2>open.log
sed 's/[[:space:]]*$//' cuts >rejected
cmp rejected "$src/rejected"
head -1 open.log
grep '^length' open.log
