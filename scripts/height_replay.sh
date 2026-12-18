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
for name in radial_splits radial_later central_splits height_splits height_scan height_raw height_online height_tight height_pairs
do
  c++ -std=c++17 -O3 -Wall -Wextra -Werror "$repo/scripts/$name.cpp" -o "$name"
done
mkdir early later prior splits pairs tight report
python3 -B "$repo/scripts/credit_inputs.py" "$joint" inputs
(cd early && ../radial_splits > clocks.txt)
cmp inputs/start.bin early/6679851.bin
(cd later && ../radial_later ../inputs/second.bin > clocks.txt)
gzip -dc "$gaps/data/final.bin.gz" | cmp - later/final.bin
(cd prior && ../central_splits ../later/9200000.bin > clocks.txt)
cmp prior/join.bin later/final.bin

(cd splits && ../height_splits ../prior/mid.bin > clocks.txt)
cmp splits/join.bin prior/end.bin

function measure_height_part() {
  local n=$1 source=$2 limit=$3
  mkdir "height-$n" "raw-$n" "online-$n"
  (cd "height-$n" && ../height_scan "$source" 350000000000 "$limit" > data.csv 2> run.log)
  (cd "raw-$n" && ../height_raw "$source" 350000000000 "$limit" > data.csv 2> run.log)
  (cd "online-$n" && ../height_online "$source" 350000000000 "$limit" > data.csv 2> run.log)
}
measure_height_part a blank 3000000
measure_height_part b ../early/3000000.bin 4254538
measure_height_part c ../early/4254538.bin 5400000
measure_height_part d ../early/5400000.bin 6376629
measure_height_part e ../early/6376629.bin 6679851
measure_height_part f ../inputs/start.bin 7472365
measure_height_part g ../inputs/first.bin 8063729
measure_height_part h ../inputs/second.bin 8600000
measure_height_part i ../later/8600000.bin 9200000
measure_height_part j ../later/9200000.bin 9780367
measure_height_part k ../prior/open.bin 10346308
measure_height_part l ../prior/mid.bin 10877627
measure_height_part m ../splits/open.bin 11403664
measure_height_part n ../splits/mid.bin 999999999
(cd tight && ../height_tight > tape.csv)
cp tight/window.csv report/height_window.csv
(cd pairs
python3 -B - <<'PY'
from pathlib import Path
import csv
for name,areas in dict(a=[85144,357342,1434966],g=[7472366],h=[8063730],l=[10831196]).items():
 v={a:[] for a in areas}
 for x in csv.DictReader(open('../height-'+name+'/lines.csv')):
    a=int(x['area'])
    if a in v: v[a].append(x)
 with open(name+'.txt','w') as f:
    for a,lines in v.items():
      print(a,len(lines),file=f)
      for x in lines: print(x['axis'],x['index'],x['sites'],file=f)
PY
../height_pairs blank <a.txt >a.csv
../height_pairs ../inputs/first.bin <g.txt >g.csv
../height_pairs ../inputs/second.bin <h.txt >h.csv
../height_pairs ../prior/mid.bin <l.txt >l.csv
)
python3 -B "$repo/scripts/summarize_heights.py" . "$ev" report > report/height_summary.txt
for file in report/height_*
do
  saved="$ev/$(basename "$file")"
  case "$file" in
    *.gz) cmp <(gzip -dc "$file") <(gzip -dc "$saved") ;;
    *) cmp "$file" "$saved" ;;
  esac
done
cat report/height_summary.txt
