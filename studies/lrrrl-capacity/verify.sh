#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp *.lean generate.py cases.py lean-toolchain "$tmp"
cp -R inputs "$tmp"
(
  cd "$tmp"
  lean --version
  python3 -B generate.py
  python3 -B cases.py
)
for f in Prices.lean SinglePrices.lean Checked.lean Profiles.lean Rows.lean coverage.json; do
  cmp "$f" "$tmp/$f"
done
cd "$tmp"
export LEAN_PATH="$tmp"
for f in Incidence Prices SinglePrices LocalModel Checked Opposite Sharp Single Words Profile Attained Profiles Patterns Rows Twenty; do
  echo "Checking $f"
  lean -DwarningAsError=true -o "$f.olean" "$f.lean" > "$f.log" || { cat "$f.log"; exit 1; }
  cat "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool|ofReduceNat|Lean.trustCompiler' "$f.log"; then exit 1; fi
done
echo "All 15 modules checked."
