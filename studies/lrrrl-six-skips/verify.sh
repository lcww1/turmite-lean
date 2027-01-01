#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B generate.py
python3 -B check.py
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
for m in Model Certificate Six Edges; do
    lean -s65536 -o "$out/$m.olean" "$m.lean"
done
leanchecker -v Model Certificate Six Edges
