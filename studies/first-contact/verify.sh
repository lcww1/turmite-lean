#!/bin/bash
# Run from the first-contact directory in a checkout including before-read.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
x=$(mktemp -d)
trap 'rm -rf "$x"' EXIT
D=evidence/fortyeight
python3 -B src/check28.py ../before-read |cmp - evidence/score.txt
python3 -B src/fortyeightcheck.py ../before-read |cmp - analysis/metal.txt
python3 -B src/golly.py --finish LLRRL
python3 -B src/golly.py --finish LRRLL
python3 -B src/golly.py --layer
python3 -B src/shortfall.py "$D" evidence/shortfall |cmp - <(grep -v '^Golly' evidence/shortfall/shortfall.txt)
python3 -B src/risks.py "$D" "$x/risks48"
diff -r analysis/risks48 "$x/risks48"
python3 -B src/density.py "$D" "$x/contact" --contact
python3 -B src/density.py "$D" "$x/signal"
diff -r analysis/contact "$x/contact"
diff -r analysis/signal "$x/signal"
python3 -B src/devices.py
python3 -B src/profile.py "$D" "$x/base" >"$x/profile.txt"
python3 -B src/matching.py "$x/base" >"$x/matches.txt"
python3 -B src/reserve.py "$D" "$x/base" >"$x/reserve.txt"
python3 -B src/ladder.py "$D" "$x/base" >"$x/ladder.txt"
python3 -B src/stream.py "$D" "$x/base" >"$x/stream.txt"
for i in matches reserve stream; do cmp analysis/$i.txt "$x/$i.txt";done
diff -r analysis/baseline "$x/base"
python3 -B src/strategy.py "$D" "$x/test" >"$x/strategy.txt"
python3 -B src/choices.py "$D" "$x/test" |cmp - analysis/choices.txt
diff -r analysis/forecast-test "$x/test"
python3 -B src/precheck.py "$D" |cmp - analysis/precheck.txt
python3 -B src/heights.py --fortyeight >"$x/heights.txt"
python3 -B src/bands.py --fortyeight >"$x/bands.txt"
echo 'Both saved trajectories and comparison tables passed.'
