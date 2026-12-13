#!/bin/sh
# Compile a directory of source produced by emit_case.py. Run in project root.
set -eu
dir=$(cd "$1" && pwd)
lake build TurmiteLean.Highways.SingleRight.Observe TurmiteLean.Highways.SingleRight.KernelChunks
export LEAN_PATH="$dir${LEAN_PATH:+:$LEAN_PATH}"
for src in "$dir"/Case*Part*.lean; do
  lake env lean -R "$dir" -o "${src%.lean}.olean" "$src"
done
for src in "$dir"/Case*.lean; do
  case "$src" in
    *Part*) continue ;;
    *) lake env lean -R "$dir" -o "${src%.lean}.olean" "$src" ;;
  esac
done
