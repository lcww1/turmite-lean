#!/bin/sh
# Fresh directory argument. The Lean source overlay must already be installed.
set -eu
tools=$(CDPATH='' cd "$(dirname "$0")" && pwd)
export L=$PWD PYTHONDONTWRITEBYTECODE=1 LEAN_NUM_THREADS=1
if [ -e "$1" ]; then echo 'Choose a new benchmark directory' >&2; exit 2; fi
mkdir -p "$1/bench"
cp lean-toolchain "$1/lean-toolchain"
cp "$tools/Grouping.lean" "$1/bench/"
c++ -std=c++17 -O3 scripts/single_right_classification/finite.cpp -o "$1/propose"
lake build TurmiteLean.Highways.SingleRight.QuickChunks TurmiteLean.Highways.SingleRight.Fused.Delta
cd "$1/bench"
python3 "$tools/probe.py" prep
python3 "$tools/probe.py" both 0
python3 "$tools/cross.py"
python3 "$tools/fanin.py" prepare
python3 "$tools/fanin.py" fan
python3 "$tools/named.py" prepare measure negative
python3 "$tools/blank.py"
python3 "$tools/probe.py" both 1
python3 "$tools/probe.py" both 2
python3 "$tools/fanin.py" regular
python3 "$tools/grouped.py"
