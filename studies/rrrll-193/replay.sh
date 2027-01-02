#!/usr/bin/env bash
# Run from any directory. Set JOSH to a local checkout to reuse a build.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd -P)"
pin=676973e9749ace20fe60731800acd8915ff425cd
JOSH="${JOSH:-$here/deps/homing-ants}"
if [ ! -d "$JOSH/.git" ]; then
  mkdir -p "$(dirname "$JOSH")"
  git clone https://github.com/josh150/homing-ants.git "$JOSH"
  git -C "$JOSH" checkout --detach "$pin"
fi
cd "$JOSH"
test "$(git rev-parse HEAD)" = "$pin"
git diff --exit-code HEAD -- '*.lean' lean-toolchain lakefile.toml lake-manifest.json
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
lake env lean --version
if [ ! -f .lake/build/lib/lean/Main.olean ]; then
  lake exe cache get Mathlib.Tactic
fi
lake build Main
work="$(mktemp -d "$here/build.XXXXXXXX")"
echo "Building in $work"
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
for name in Boundary Account Layer SharpRows SharpFollow WriteRows Compact Check Result Discount Lift Motion Fresh EntryCut Track ClockCut Balance Edge EdgeClock Threshold Roster{0..10} Extra Assembly Chunk{0..7} Combine Final Batch{0..23} Growth Verify{0..31} Collect NewTrack NewEdge NewClock NewThreshold NewAssembly Improved Table{0..24} Inside FullWall InsideTrack InsideEdge InsideClock InsideThreshold InsideAssembly Test{0..15} Gather Result225 confirmation Sheet{0..52} Advance FrontTrack FrontEdge FrontClock FrontThreshold FrontReserve FrontAssembly CheckPart{0..23} Together Best Confirm205 PairTest PairTrack PairEdge PairClock PairThreshold PairReserve Result204 Confirm204 Stripes EvenLine ExcursionParity RoundTrack HorizonEdge HorizonClock Horizon Rate Result194 Confirm194 Examples Tiles Vault Lane Arcs AdvanceTile TrackTiles ReserveTile RidgeBound Result193 Confirm193; do
  echo "Checking $name"
  lake env lean -s65536 -R "$here" -o "$work/$name.olean" "$here/$name.lean"
done
