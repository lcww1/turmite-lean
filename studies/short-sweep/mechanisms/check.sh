#!/usr/bin/env bash
# Run from a copy of this proof directory. Paths to the Field Atlas and the
# separately built LLRR dependency are absolute. Scratch must be new.
set -euo pipefail
cd "$(dirname "$0")"
test "$#" -eq 3
field="$1/data/short-sweep"
d="$field/decisions"
a="$field/mechanisms"
base=$2
scratch=$3
test -f "$base/.lake/build/lib/lean/TurmiteLean/Parity/OverflowGrowth.olean"
mkdir "$scratch"
shasum -a 256 -c sources.sha256
for file in memory/*.lean; do cmp "$file" "$a/memory/proof/${file##*/}"; done
for file in columns/*.lean; do cmp "$file" "$a/columns/replay/${file##*/}"; done
cmp gaps/Traffic.lean "$a/gaps/proof/Traffic.lean"
for file in Census Returns; do cmp "gaps/$file.lean" "$a/gaps/returns/$file.lean"; done
cmp entrance/Volley.lean "$a/entrance/Volley.lean"
bash "$a/memory/proof/recheck.sh" "$d" "$scratch/memory"
bash "$a/columns/replay/proof.sh" "$d" "$scratch/columns"
bash "$a/gaps/proof/check.sh" "$d" "$base" "$scratch/traffic"
bash "$a/gaps/returns/check.sh" "$scratch/traffic" "$base" "$scratch/returns"
bash "$a/gaps/returns/census.sh" "$scratch/census"
cp entrance/Volley.lean "$scratch/"
cd "$scratch"
export LEAN_PATH="$PWD" LEAN_NUM_THREADS=2
lean -o Volley.olean Volley.lean
leanchecker --verbose Volley
