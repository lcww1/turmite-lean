#!/bin/sh
# Compile the extension in the pinned Homing Ants environment.
# The caller provides a clean checkout with the pinned Mathlib cache.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
cd "${1:?Provide the path to a checkout of josh150/homing-ants}"
test "$(git rev-parse HEAD)" = 676973e9749ace20fe60731800acd8915ff425cd
git diff --quiet HEAD --
shasum -a 256 -c SHA256SUMS >/dev/null
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$here/FirstHit.lean" "$work/"
lake build Solution
lake env lean -s65536 -R "$work" -o "$work/FirstHit.olean" "$work/FirstHit.lean" > "$work/report" 2>&1 || {
  cat "$work/report"
  exit 1
}
cat "$work/report"
for theorem in maximum logarithmic five; do
  grep -Fxq "'WordAnt.FirstHit.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/report"
done
LEAN_PATH="$work" lake env leanchecker -v FirstHit
echo "FirstHit passed the kernel replay."
