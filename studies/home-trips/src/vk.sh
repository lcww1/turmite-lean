#!/bin/bash
set -euo pipefail
D=evidence/lrrll
mkdir -p "$D" work/vk
if ! test -s "$D/replay.txt";then
 for f in records layers grid checkpoints edge rare;do head -1 "$BASE/evidence/lrrll/$f.csv" >"$D/$f.csv";done
 cp "$BASE/forecast25.txt" "$D/forecast.txt"
fi
while read -r i off n len end;do
 if [ -e "work/vk/ok-$i" ];then continue;fi
 until test -s "run/starts-$i.bin.zst";do sleep 5;done
 zstd -qdc run/starts-$i.bin.zst >work/vk/block.bin
 test "$(wc -c <work/vk/block.bin)" = "$((16400*n))"
 if [ "$((i%100))" -eq 1 ];then
   TERM=xterm timeout 6s script -qec nvtop "work/vk/nvtop-$i.log" </dev/null >/dev/null 2>&1 &
 fi
 bin/gpu 2 work/vk/block.bin "run/c$i.bin" "$D" "run/report$((i-1)).bin" "run/report$i.bin" "$len" >>"$D/replay.txt" 2>>work/vk/device.log
 python3 -B src/terminal.py "run/report$i.bin" "run/c$i.bin" "run/terminal$i.csv"
 awk -F, '$3==25{print $1,$2,$4,$6}' "run/terminal$i.csv" |tee -a run/watch.txt
 touch "work/vk/ok-$i"; final=$i
done <run/stages
cp "run/terminal$final.csv" "$D/terminal.csv"; cp "run/c$final.bin" "$D/end.bin"
date -u
