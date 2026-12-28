#!/bin/bash
set -euo pipefail
D=evidence/lrrll
mkdir -p "$D"
for f in records layers grid checkpoints;do head -1 "$BASE/evidence/lrrll/$f.csv" >"$D/$f.csv";done
echo 'move,x,y,heading,colour,faceLayer' >"$D/edge.csv"
echo 'start,length,count,Rbefore,Rafter' >"$D/rare.csv"
cp "$BASE/forecast23.txt" "$D/forecast.txt"
clang++ -Wall -O3 -std=c++20 -fobjc-arc -framework Foundation -framework Metal src/monitor.mm -o work/monitor
while read -r i offset count len end;do
 until [ -f run/c$i.bin ];do sleep 1;done
 macmon pipe -i 550 -s 0 >run/gpu-$i.txt &
 watcher=$!
 trap 'kill "$watcher" 2>/dev/null || :' EXIT
 work/monitor 2 run/starts-$i.bin run/c$i.bin "$D" run/report$((i-1)).bin run/report$i.bin "$len" >>"$D/replay.txt"
 kill "$watcher" 2>/dev/null || :
 wait "$watcher" 2>/dev/null || :
 trap - EXIT
 python3 -B src/terminal.py run/report$i.bin run/c$i.bin run/terminal$i.csv
 awk -F, '$3==23{print $1,$2,$4,$6}' run/terminal$i.csv | tee -a run/watch.txt
 zstd -q -3 -T2 "run/starts-$i.bin" -o "run/starts-$i.bin.zst.tmp"
 zstd -qdc "run/starts-$i.bin.zst.tmp" | cmp - "run/starts-$i.bin"
 mv "run/starts-$i.bin.zst.tmp" "run/starts-$i.bin.zst"
 rm "run/starts-$i.bin"
 touch "run/ok-$i"
 final=$i
done <run/stages
i=$final
cp "run/terminal$i.csv" "$D/terminal.csv"
cp "run/c$i.bin" "$D/end.bin"
date -u
