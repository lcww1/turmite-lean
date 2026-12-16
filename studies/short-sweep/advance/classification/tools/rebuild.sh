#!/bin/sh
# Run inside a disposable fast-checker checkout at the commit specified by install.py.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
prefix=TurmiteLean.Highways.SingleRight
python3 "$here/install.py"
case "$1" in
  index)
    lake build "$prefix.CombinedIndex" "$prefix.FrontierIndex" "$prefix.Queue"
    lake env leanchecker --verbose "$prefix.CombinedIndex" "$prefix.FrontierIndex" "$prefix.Queue" ;;
  all)
    # Full prior proofs and generator inputs. This is a long cold build.
    sh scripts/single_right_reuse/check.sh all
    sh scripts/single_right_reuse/check.sh replay
    lake build "$prefix.CombinedProgress" "$prefix.Queue"
    lake env lean "$here/CombinedAudit.lean"
    python3 scripts/single_right_classification/finite.py --quick --grid 1312 624 36 --horizontal 41
    python3 scripts/single_right_classification/finite.py --quick --grid 1442 670 72 45
    lake build "$prefix.FrontierProgress"
    lake env lean "$here/FrontierAudit.lean"
    # Replay the additional rolling histories, then the combined and new modules.
    lake env python3 "$here/replay.py" ;;
  *)
    echo 'Select index or all.' >&2
    exit 2 ;;
esac
lake build
