#!/bin/sh
# Negative control for a lost right turn in the two-part length-13 proof.
set -eu
cd "$(dirname "$0")/../.."
sh scripts/single_right_classification/check.sh short
dir=$(mktemp -d .lake/gap.XXXXXXXX)
cat > "$dir/Gap.lean" <<'LEAN'
import TurmiteLean.Highways.SingleRight.JoinFinite
set_option maxHeartbeats 0
set_option maxRecDepth 200000
#finite_part testGap0 11 40 "" 2048 8999
#finite_part testGap1 11 40 ".lake/finite-input/13/1.txt" 2048 8920
#join_finite joinedGap testGap 2
LEAN
if lake env lean "$dir/Gap.lean" >"$dir/log" 2>&1; then
  echo "The incorrect join unexpectedly passed" >&2
  exit 1
fi
grep -F '(kernel) application type mismatch' "$dir/log"
grep -F 'chain testGap0 testGap1' "$dir/log"
