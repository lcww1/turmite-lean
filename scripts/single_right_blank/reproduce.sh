#!/bin/sh
# Run from a source checkout or the portable package. Keep every rerun separate.
set -eu
cd "$(dirname "$0")/../.."
src=scripts/single_right_blank
data=docs/single_right_blank_data
mkdir -p .lake
out=$(mktemp -d .lake/blank-replay.XXXXXXXX)
echo "Outputs in $out"
cxx=${CXX:-c++}

compile() {
  "$cxx" -std=c++17 -O3 -Wall -Wextra "$src/$1.cpp" -o "$out/$1"
}

literal() {
  "$out/replay" "$1" "$2" "$3" > "$out/$1.csv" 2> "$out/$1.receipt"
  cmp "$data/$1.csv" "$out/$1.csv"
  tr ' ' ',' < "$out/$1.receipt" > "$out/$1.onset"
  grep "^$1," "$data/exception_onsets.csv" > "$out/$1.expected"
  cmp "$out/$1.onset" "$out/$1.expected"
  cat "$out/$1.receipt"
}

case ${1:-quick} in
  quick)
    python3 -B "$src/ledger.py" > "$out/Ledger.lean"
    cmp "$out/Ledger.lean" TurmiteLean/Highways/SingleRight/Ledger.lean
    lake build TurmiteLean.Highways.SingleRight.Ledger
    lake build
    lake env lean "$src/Audit.lean"
    lake env leanchecker --verbose TurmiteLean.Highways.SingleRight
    lake env lean --run "$src/CheckProjections.lean" "$data/entrances.csv" "$data/projections.txt"
    compile symbolic
    "$out/symbolic" > "$out/symbolic.receipt"
    cmp "$data/symbolic.receipt" "$out/symbolic.receipt"
    cat "$out/symbolic.receipt"
    compile verify
    "$out/verify" 65 65 < "$data/entrances.csv" > "$out/65.projected"
    grep '^65 ' "$data/projections.txt" > "$out/65.expected"
    cmp "$out/65.projected" "$out/65.expected"
    compile replay
    literal 65 540000000 5132
    ;;
  finite)
    compile verify
    "$out/verify" 7 689 < "$data/entrances.csv" > "$out/projections.txt"
    cmp "$data/projections.txt" "$out/projections.txt"
    lake build TurmiteLean.Highways.SingleRight.Classification
    lake env lean --run "$src/CheckProjections.lean" "$data/entrances.csv" "$out/projections.txt"
    ;;
  literal)
    compile replay
    literal 65 540000000 5132
    literal 143 12899000000 11372
    literal 283 52135000000 22572
    ;;
  native)
    # This Lake executable target is configured in the portable bundle.
    lake build checkBlank
    .lake/build/bin/checkBlank > "$out/lean-results.txt"
    cmp "$data/lean-results.txt" "$out/lean-results.txt"
    cat "$out/lean-results.txt"
    ;;
  *)
    echo 'Select quick, finite, literal or native.' >&2
    exit 2
    ;;
esac
echo "Checks passed in $out"
