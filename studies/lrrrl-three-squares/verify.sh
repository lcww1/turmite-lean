#!/bin/sh
set -eu
cd "$(dirname "$0")"
src=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp Core.lean Three.lean direct.py buildcert.py "$tmp/"
cd "$tmp"
python3 -B direct.py
python3 -B buildcert.py
for f in FaceA FaceB FaceC; do cmp "$f.lean" "$src/$f.lean"; done
export LEAN_PATH="$tmp" LEAN_NUM_THREADS=2
lean --version
for f in Core FaceA FaceB FaceC Three; do
  lean -DwarningAsError=true -o "$f.olean" "$f.lean" > "$f.log" || { cat "$f.log"; exit 1; }
  cat "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool|ofReduceNat|Lean.trustCompiler' "$f.log"; then exit 1; fi
done
