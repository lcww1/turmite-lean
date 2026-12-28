#!/bin/bash
# Linux, g++ or clang++. Run from the study root.
set -euo pipefail
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
for n in minimum lower funding; do
 ${CXX:-c++} -std=c++20 -O3 "src/$n.cpp" -o "$out/$n"
 "$out/$n" >"$out/$n.txt"
 if [ "${1:-}" = --write ];then cp "$out/$n.txt" "evidence/$n.txt";fi
 cmp "evidence/$n.txt" "$out/$n.txt"
 head -n1 "$out/$n.txt";tail -n1 "$out/$n.txt"
done
