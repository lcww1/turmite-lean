#!/bin/sh
# Recheck the requested targets with controlled module parallelism.
set -eu
cd "$(dirname "$0")/../.."
prefix=TurmiteLean.Highways.SingleRight
here=scripts/single_right_classification
jobs=${JOBS:-3}
mkdir -p .lake
d=$(mktemp -d .lake/replay.XXXXXXXX)
printf 'Logs in %s\n' "$d"
case ${1:-general} in
  general)
    for m in AffineMachine AffineChunks AffineSweep AffineSound AffineObserve PairMachine PairChunks Interpolate PairSound IntervalObserve FiniteChunks JoinFinite Horizontal ClassificationCore Pending; do
      lake build "$prefix.$m"
      lake env leanchecker --verbose "$prefix.$m"
    done ;;
  tail)
    mkdir -p .lake/affine-input
    c++ -std=c++17 -O3 "$here/proposals.cpp" -o "$d/proposals"
    "$d/proposals" .lake/affine-input
    python3 -B "$here/batch.py" --jobs "$jobs" --logs "$d"
    lake build "$prefix.BlankTail" ;;
  interval)
    for i in 0 1 2 3 4; do
      nice -n 15 lake build "$prefix.Replay.I250P$i"
    done
    lake build "$prefix.BlankInterval" ;;
  143|283)
    python3 -B "$here/finite.py" "$1"
    python3 -B "$here/batch.py" --finite "$1" --jobs "$jobs" --logs "$d"
    lake build "$prefix.Checked$1" ;;
  short)
    python3 -B "$here/finite.py" 13 --stride 9000
    python3 -B "$here/batch.py" --jobs 1 --finite 13 --logs "$d"
    lake build "$prefix.Checked13" ;;
  all)
    sh scripts/single_right_kernel/check.sh all
    for section in general interval tail 143 283; do
      sh "$here/check.sh" "$section"
    done
    lake build "$prefix.Three"
    lake env lean "$here/Audit.lean" ;;
  *)
    echo 'Select general, short, interval, tail, 143, 283 or all.' >&2
    exit 2 ;;
esac
lake build
