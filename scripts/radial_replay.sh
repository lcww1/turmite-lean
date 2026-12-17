#!/usr/bin/env bash
# Run from the repository root with a fresh output path. The three
# arguments are the published joint and gap directories, and output.
set -euo pipefail
joint=$(cd "$1" && pwd -P)
gaps=$(cd "$2" && pwd -P)
repo=$PWD
ev=$repo/docs/llrr_lap_range_evidence
mkdir "$3"
cd "$3"
for name in splits later scan bands audit
do
  c++ -std=c++17 -O3 -Wall -Wextra -Werror "$repo/scripts/radial_$name.cpp" -o "$name-bin"
done
mkdir splits later
python3 -B "$repo/scripts/credit_inputs.py" "$joint" inputs
(cd splits && ../splits-bin > clocks.txt)
cmp inputs/start.bin splits/6679851.bin
(cd later && ../later-bin ../inputs/second.bin > clocks.txt)
gzip -dc "$gaps/data/final.bin.gz" | cmp - later/final.bin

function compare_radial_part() {
  local label=$1 source=$2 end=$3
  mkdir "$label" "check$label"
  (cd "$label" && ../scan-bin "$source" 250000000000 "$end" > radial.csv 2> progress.log)
  (cd "check$label" && ../bands-bin "$source" 250000000000 "$end" > test.csv 2> run.log)
}
compare_radial_part a blank 3000000
compare_radial_part b ../splits/3000000.bin 4254538
compare_radial_part c ../splits/4254538.bin 5400000
compare_radial_part d ../splits/5400000.bin 6376629
compare_radial_part e ../splits/6376629.bin 6679851
compare_radial_part f ../inputs/start.bin 7472365
compare_radial_part g ../inputs/first.bin 8063729
compare_radial_part h ../inputs/second.bin 8600000
compare_radial_part i ../later/8600000.bin 9200000
compare_radial_part j ../later/9200000.bin 1000000000

mkdir audita auditb auditf auditg audith report
./audit-bin blank 64 55776 85144 94168 1434966 2538664 > audita/cases.csv
./audit-bin splits/3000000.bin 4043992 4116658 > auditb/cases.csv
./audit-bin inputs/start.bin 7283970 7341034 > auditf/cases.csv
./audit-bin inputs/first.bin 7472366 > auditg/cases.csv
./audit-bin inputs/second.bin 8063730 > audith/cases.csv
python3 -B "$repo/scripts/summarize_radial.py" . "$ev" "$joint" "$gaps" report > report/radial_summary.txt
for file in report/radial_*
do
  saved="$ev/$(basename "$file")"
  case "$file" in
    *.gz) cmp <(gzip -dc "$file") <(gzip -dc "$saved") ;;
    *) cmp "$file" "$saved" ;;
  esac
done
cat report/radial_summary.txt
