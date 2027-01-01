#!/bin/sh
set -eu
cd "$(dirname "$0")"
src="$PWD"
work=$(mktemp -d "${TMPDIR:-/tmp}/twelve.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cp *.lean "$work/"
cd "$work"
lean --version
c++ -std=c++17 -O3 -Wall -Wextra -pedantic "$src/project.cpp" -o project
./project "$src/certificate.txt"
python3 "$src/generate.py" . .
export LEAN_PATH="$work"
lean -s65536 -o Common.olean Common.lean
printf '%s\n' Rooms*.lean Pairs*.lean | xargs -P "${JOBS:-4}" -n 1 sh -c '
  lean -s65536 -o "${1%.lean}.olean" "$1"
' build
for mod in Catalogue Tables Miller Twelve Plane Tail; do
  lean -s65536 -o "$mod.olean" "$mod.lean"
done
lean -s65536 --stdin <<'LEAN'
import Tail
#print axioms Twelve.roomBound
#print axioms Twelve.pairBound
#print axioms Twelve.oneBound
LEAN
