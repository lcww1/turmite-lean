#!/bin/sh
set -eu
cd "$(dirname "$0")"
src="$PWD"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/scattering.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
cp *.py east.csv "$tmp/"
cd "$tmp"
unset PYTHONOPTIMIZE
python3 parents.py
python3 union.py
python3 edge.py
python3 certify.py
cmp certified.csv "$src/certified.csv"
python3 literal.py
python3 check21.py
