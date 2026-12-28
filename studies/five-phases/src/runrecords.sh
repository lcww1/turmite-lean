#!/bin/bash
set -euo pipefail
mkdir -p work evidence/records
python3 -B src/genFive.py src/monitor.mm work/record.mm
clang++ -O3 -fobjc-arc -std=c++20 -framework Metal -framework Foundation work/record.mm -o work/record
macmon pipe -i 1000 -s 0 >work/gpu-records.txt &
pid=$!
trap 'kill "$pid" 2>/dev/null || :' EXIT
for p in 0 3 4;do
 d=evidence/records/$p
 mkdir -p "$d"
 old=-
 for i in {1..8};do
  work/record "$p" "bank/$p/start$i.bin" "bank/$p/c$i.bin" "$d" "$old" work/record-$p-$i.bin 2097152 | tee -a "$d/replay.txt"
  old=work/record-$p-$i.bin
 done
 cp "bank/$p/c8.bin" "$d/end.bin"
done
date -u
