#!/bin/bash
# Full optional regeneration on Apple Silicon. First argument is the pinned
# layer-visits study, second a new, empty output path which must not exist.
set -euo pipefail
export BASE=$(cd "${1:?path to studies/layer-visits}" && pwd)
here=$(cd "$(dirname "$0")" && pwd)
test -f "$BASE/transfer/next.txt"
(cd "$BASE" && shasum -a 256 -c SHA256SUMS >/dev/null)
test ! -e "${2:?unused path for run}"
mkdir "$2"
cd "$2"
mkdir -p work evidence/control tmp
cp -R "$here" src
export TMPDIR="$PWD/tmp" FRESH=1
bash src/cpu.sh
bash src/monitor.sh
python3 -B src/check_forecast.py evidence/lrrll
python3 -B src/double.py evidence/lrrll run/starts-27.bin
bash src/phase.sh
clang++ -O3 -std=c++20 -fobjc-arc -framework Foundation -framework Metal src/panel.mm -o work/panel
bash src/panels.sh
bash src/runrecords.sh
for p in 0 1 2 3 4;do
  if [ "$p" = 1 ] || [ "$p" = 2 ];then
    name=llrrl;last=34
    if [ "$p" = 2 ];then name=lrrll;last=45;fi
    mkdir -p "evidence/records/$p"
    for f in grid records layers;do
      awk -F, -v last="$last" 'NR==1 || $1<=last' "$BASE/$name/$f.csv" >"evidence/records/$p/$f.csv"
    done
  fi
done
awk -F, 'NR==1 || $3==22' "$BASE/llrrl/terminal.csv" >evidence/llrrl22.csv
clang++ -O3 -std=c++20 src/control.cpp -o work/control
for p in 0 1 2 3 4;do work/control "$p" >"evidence/control/$p.txt"; done
python3 -B src/compare.py evidence
python3 -B src/cuts.py evidence
python3 -B src/west.py evidence
python3 -B src/sensitivity.py evidence
python3 -B src/next22.py evidence >forecast22.txt
python3 -B src/verify.py
for f in comparison layer_counts pairwise template cuts density extension-cuts west sensitivity;do
  cmp "evidence/$f.csv" "$here/../evidence/$f.csv"
done
for f in crossing.csv double.csv end.bin terminal.csv records.csv;do
  cmp "evidence/lrrll/$f" "$here/../evidence/lrrll/$f"
done
