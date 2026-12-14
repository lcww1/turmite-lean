#!/bin/sh
# Rebuild from a clean source export or an existing checkout.
set -eu
cd "$(dirname "$0")/../.."
p=TurmiteLean.Highways.SingleRight
here=scripts/single_right_reuse
jobs=${JOBS:-3}
mkdir -p .lake
logs=$(mktemp -d .lake/single-right-reuse.XXXXXXXX)
printf 'Logs in %s\n' "$logs"
case ${1:-quick} in
  quick)
    lake build "$p.Window" "$p.Rejoin" "$p.ReuseIndex"
    python3 -B "$here/controls.py"
    python3 -B "$here/index.py" ;;
  survey)
    python3 -B "$here/survey.py" --jobs "$jobs" --logs "$logs/survey"
    python3 -B "$here/sliding.py" --logs "$logs/sliding" ;;
  benchmark)
    python3 -B "$here/batch.py" --length 242 --prepare-only --logs "$logs/prepare"
    python3 -B "$here/benchmark.py" --output "$logs/benchmark.csv"
    python3 -B "$here/share_cost.py" --output "$logs/share_cost.csv" ;;
  batch)
    python3 -B "$here/batch.py" --logs "$logs/batch" --jobs "$jobs" ;;
  all)
    # Includes the older large proofs. Surveys are independent.
    sh scripts/single_right_finite/check.sh all
    sh "$here/check.sh" quick
    sh "$here/check.sh" batch
    lake build "$p.ReuseProgress"
    lake env lean "$here/Audit.lean" ;;
  replay)
    # Additional kernel pass over the general proofs and joined modules.
    set -- "$p.DeltaRows" "$p.LocalReuse" "$p.LocalTransfer" "$p.Window" \
      "$p.QuickMachine" "$p.QuickStep" "$p.QuickSound" "$p.QuickChunks" \
      "$p.Shared" "$p.SplitInputs" "$p.Rejoin" "$p.ReuseIndex"
    for n in 12 14 30 33 49 50 53 98 103 129 150 158 175 177 185 204 208 225 242 248 275 285 290 311; do
      set -- "$@" "$p.Checked$n"
    done
    lake env leanchecker --verbose "$@" "$p.ReuseProgress" ;;
  *)
    echo 'Select quick, survey, benchmark, batch, all or replay.' >&2
    exit 2 ;;
esac
lake build
