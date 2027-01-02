#!/usr/bin/env bash
# Optional JOSH and BASE_BUILD must be absolute paths.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd -P)"
study="$(cd "$here/../rrrll-193" && pwd -P)"
export JOSH="${JOSH:-$study/deps/homing-ants}"
log="$(mktemp)"
trap 'rm -f "$log" "$log.axioms"' EXIT
if [ -z "${BASE_BUILD:-}" ]; then
  bash "$study/replay.sh" | tee "$log"
  BASE_BUILD="$(sed -n 's/^Building in //p' "$log" | tail -1)"
fi
test -f "$BASE_BUILD/Result193.olean"
cd "$JOSH"
test "$(git rev-parse HEAD)" = 676973e9749ace20fe60731800acd8915ff425cd
git diff --exit-code HEAD -- '*.lean' lean-toolchain lakefile.toml lake-manifest.json
export LEAN_PATH="$BASE_BUILD${LEAN_PATH:+:$LEAN_PATH}"
lake env lean --version
lake env lean -s65536 -R "$here" "$here/Occupation.lean" | tee "$log"
grep 'depends on axioms' "$log" > "$log.axioms"
diff -u "$here/verification.txt" "$log.axioms"
