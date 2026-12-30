#!/bin/bash
# Set BASE to the pinned study. UPSTREAM is the CPU run directory on the source system, e.g. host:/path/to/run.
set -euo pipefail
D=evidence/lrrll
mkdir -p "$D" work
if ! test -f "$D/replay.txt";then
  for f in records layers grid checkpoints;do head -1 "$BASE/evidence/lrrll/$f.csv" >"$D/$f.csv";done
  echo 'move,x,y,heading,colour,faceLayer' >"$D/edge.csv"
  echo 'start,length,count,Rbefore,Rafter' >"$D/rare.csv"
  cp "$BASE/forecast27.txt" "$D/forecast.txt"
fi
clang++ -Wall -O3 -std=c++20 -fobjc-arc -framework Foundation -framework Metal src/monitor.mm -o work/monitor
final=0
while read -r i offset count len end;do
  final=$i
  if [ -e "run/ok-$i" ];then continue;fi
  until scp -qo BatchMode=yes -o ConnectTimeout=10 "$UPSTREAM/starts-$i.bin.zst" run/pending.zst </dev/null 2>work/scp.log && scp -qo BatchMode=yes -o ConnectTimeout=10 "$UPSTREAM/c$i.bin" "run/c$i.bin" </dev/null 2>>work/scp.log;do sleep 6;done
  zstd -qdc run/pending.zst >run/block.bin
  test "$(wc -c <run/block.bin)" -eq "$((16400*count))"
  macmon pipe -i 300 -s 0 >run/gpu-$i.txt &
  watcher=$!
  trap 'kill "$watcher" 2>/dev/null || :' EXIT
  work/monitor 2 run/block.bin run/c$i.bin "$D" run/report$((i-1)).bin run/report$i.bin "$len" >>"$D/replay.txt"
  kill "$watcher" 2>/dev/null || :
  wait "$watcher" 2>/dev/null || :
  trap - EXIT
  python3 -B src/terminal.py run/report$i.bin run/c$i.bin run/terminal$i.csv
  awk -F, '$3==27{print $1,$2,$4,$6}' run/terminal$i.csv | tee -a run/watch.txt
  touch "run/ok-$i"
done <run/stages
cp "run/terminal$final.csv" "$D/terminal.csv"
cp "run/c$final.bin" "$D/end.bin"
rm run/block.bin run/pending.zst
date -u
