#!/usr/bin/env bash
# Run at the repository root. Inputs are the two pinned Atlas directories
# in the report and a fresh output path. The serial replay shares anchors.
set -euo pipefail
joint=$(cd "$1" && pwd -P)
gaps=$(cd "$2" && pwd -P)
repo=$PWD
ev=$repo/docs/llrr_lap_range_evidence
mkdir "$3"
cd "$3"
for name in radial_splits radial_later radial_bands central_splits central_scan central_swing central_column
do
  c++ -std=c++17 -O3 -Wall -Wextra -Werror "$repo/scripts/$name.cpp" -o "$name"
done
mkdir early later splits columns report
python3 -B "$repo/scripts/credit_inputs.py" "$joint" inputs
(cd early && ../radial_splits > clocks.txt)
cmp inputs/start.bin early/6679851.bin
(cd later && ../radial_later ../inputs/second.bin > clocks.txt)
gzip -dc "$gaps/data/final.bin.gz" | cmp - later/final.bin
(cd splits && ../central_splits ../later/9200000.bin > clocks.txt)
cmp splits/join.bin later/final.bin

function measure_central_part() {
  local n=$1 source=$2 limit=$3
  mkdir "central-$n" "swing-$n"
  (cd "central-$n" && ../central_scan "$source" 300000000000 "$limit" > data.csv 2> run.log)
  (cd "swing-$n" && ../central_swing "$source" 300000000000 "$limit" > data.csv 2> run.log)
  if [[ $n == k || $n == l ]]; then
    mkdir "check-$n"
    (cd "check-$n" && ../radial_bands "$source" 300000000000 "$limit" > data.csv 2> run.log)
  fi
}
measure_central_part a blank 3000000
measure_central_part b ../early/3000000.bin 4254538
measure_central_part c ../early/4254538.bin 5400000
measure_central_part d ../early/5400000.bin 6376629
measure_central_part e ../early/6376629.bin 6679851
measure_central_part f ../inputs/start.bin 7472365
measure_central_part g ../inputs/first.bin 8063729
measure_central_part h ../inputs/second.bin 8600000
measure_central_part i ../later/8600000.bin 9200000
measure_central_part j ../later/9200000.bin 9780367
measure_central_part k ../splits/open.bin 10346308
measure_central_part l ../splits/mid.bin 999999999

./central_column blank 85144 > columns/early.csv
./central_column blank 357342 > columns/high.csv
./central_column inputs/first.bin 7472366 > columns/first.csv
./central_column inputs/second.bin 8063730 > columns/second.csv
./central_column splits/mid.bin 10831196 > columns/last.csv
python3 -B "$repo/scripts/summarize_central.py" . "$ev" report > report/central_summary.txt
for file in report/central_*
do
  saved="$ev/$(basename "$file")"
  case "$file" in
    *.gz) cmp <(gzip -dc "$file") <(gzip -dc "$saved") ;;
    *) cmp "$file" "$saved" ;;
  esac
done
cat report/central_summary.txt
