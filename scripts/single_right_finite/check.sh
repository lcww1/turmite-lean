#!/bin/sh
# Run from the repository or a complete source export. Cap parallel Lake jobs.
set -eu
cd "$(dirname "$0")/../.."
p=TurmiteLean.Highways.SingleRight
here=scripts/single_right_finite
jobs=${JOBS:-3}
mkdir -p .lake
logs=$(mktemp -d .lake/single-right-finite.XXXXXXXX)
printf 'Logs in %s\n' "$logs"

case ${1:-quick} in
  quick)
    lake build "$p.CommonPrefix" "$p.IntervalSummary" "$p.PairFiles" "$p.BatchIndex" "$p.Neighbours"
    lake env leanchecker --verbose "$p.CommonPrefix" "$p.IntervalSummary" "$p.PairFiles" "$p.BatchIndex" "$p.Neighbours"
    python3 -B "$here/index.py" ;;
  survey)
    python3 -B "$here/study.py" ;;
  outstanding-survey)
    python3 -B "$here/study.py" --outstanding ;;
  cross)
    python3 -B "$here/cross.py" ;;
  short)
    python3 -B "$here/short.py" --jobs "$jobs" --logs "$logs/short"
    lake build "$p.BatchShort" ;;
  293|492|494|507|533|558|574)
    python3 -B "$here/blocks.py" "$1" --jobs "$jobs" --logs "$logs/$1" ;;
  all)
    # All long proofs, including the baseline. The prefix scout is independent.
    sh scripts/single_right_classification/check.sh all
    for section in quick short 293 492 494 574 533 558 507; do
      sh "$here/check.sh" "$section"
    done
    lake build "$p.FiniteProgress"
    lake env lean "$here/Audit.lean" ;;
  *)
    echo 'Select quick, survey, outstanding-survey, cross, short, 293, 492, 494, 507, 533, 558, 574 or all.' >&2
    exit 2 ;;
esac
lake build
