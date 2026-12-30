#!/bin/bash
# Validation of the portable study. Run from the Study directory with a clean pinned checkout.
set -euo pipefail
export LC_ALL=C
P="$(cd "$1" && pwd)"
test "$(git -C "$P" rev-parse HEAD)" = "f04080c2d499fcbd7c41d5228011400d263193bc"
B="$P/studies/shared-height"
python3 -B src/verify_sources.py
python3 -B src/twentyfourcheck.py "$B"
python3 -B src/heights.py --twentyfour
python3 -B src/bands.py --twentyfour
D=evidence/twentyfour
python3 -B src/adjacent.py "$D" "$D"
python3 -B src/last.py "$D" "$D"
python3 -B src/opening.py "$D"
python3 -B src/precheck.py "$D"
python3 -B src/change.py "$B"
python3 -B src/golly.py --finish LLRRL
python3 -B src/golly.py --finish LRRLL
python3 -B src/check27.py "$B"
python3 -B src/golly.py --layer
python3 -B src/record.py "$P"
python3 -B src/wall.py "$B"
python3 -B src/compare.py
echo "Portable checks complete"
