#!/bin/sh
# Run from the parent of sweeper, in a fresh scratch copy. See REPLAY.md for offline builds.
set -eu
export PYTHONDONTWRITEBYTECODE=1
PY=${PYTHON:-python3}
mkdir -p check
"$PY" sweeper/code/word_tables.py check
"$PY" sweeper/code/finite_words.py check
for f in check/Letters.lean check/Sites.lean check/Replay*.lean check/Packages.lean; do cmp "$f" "sweeper/lean/${f##*/}"; done
if [ "${1:-}" = "--full" ]; then
  (cd sweeper/lean && sh build.sh)
  (cd sweeper/lean && for q in 0 1 2;do cp "Recover$q.lean" "../../check/save$q";done
    lake env lean ../code/ExportCaps.lean
    for q in 0 1 2; do cmp "Recover$q.lean" "../../check/save$q";done)
  for x in q0-n0.txt q1-n1.txt q2-n107.txt tiles.csv; do cmp "sweeper/lean/$x" "sweeper/inputs/$x";done
  for x in entrance last_writes blank_suffix;do "${CXX:-c++}" -std=c++17 -O3 "sweeper/code/$x.cpp" -o "check/$x";done
  cp sweeper/inputs/*.txt check/
  (cd check && ./entrance > entrance.log && ./last_writes > writer.log && ./blank_suffix > whole.csv)
  for file in entrance.log writer.log writers.csv;do cmp "check/$file" "sweeper/data/$file";done
  gzip -dc sweeper/data/whole.csv.gz |cmp - check/whole.csv
fi
"$PY" sweeper/code/prelude.py sweeper/data/whole.csv.gz
"$PY" sweeper/code/join.py
"$PY" sweeper/code/envelope.py
"$PY" sweeper/code/write_tables.py check/Generated.lean
"$PY" sweeper/code/write_slots.py check/Slots.lean
cmp sweeper/lean/Generated.lean check/Generated.lean
cmp sweeper/lean/Slots.lean check/Slots.lean
"$PY" sweeper/code/shape.py
"$PY" sweeper/code/blank_check.py sweeper/data/whole.csv.gz
"$PY" sweeper/code/profiles.py 150
"$PY" sweeper/code/predict1000.py
gzip -dc sweeper/data/far.csv.gz >check/far.csv
if [ "${1:-}" = "--full" ];then
  "${CXX:-c++}" -std=c++17 -O3 sweeper/code/far.cpp -o check/far
  check/far >check/far-rerun.csv
  cmp check/far.csv check/far-rerun.csv
fi
"$PY" sweeper/code/check1000.py check/far.csv >check/observed-1000.txt
cmp check/observed-1000.txt sweeper/data/observed-1000.txt
echo "All comparisons passed"
