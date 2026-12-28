#!/bin/bash
set -euo pipefail
# Use PREV and LAST for the two earlier CPU block chains, or set
# FRESH=1 to consume five newly generated bank folders at width 128.
run_piece(){
 local p=$1 k=$2 size=128 exp=21 path=bank/$1/start$2.bin end=bank/$1/c$2.bin dir=evidence/p$1
 if [ "${FRESH:-0}" != 1 ];then
   if [ "$p" = 1 ];then
    if [ "$k" -gt 4 ];then return;fi
    size=96;exp=18
    path="$LAST/run/chunk-$((k-1)).bin";end="$LAST/expansion/part-$((k-1)).bin"
    if [ "$k" = 1 ];then path="$PREV/work/both.bin";end="$PREV/results/holdout/end.bin";fi
   elif [ "$p" = 2 ];then
    size=96;exp=18
    path="$LAST/lr/states-$k.bin";end="$LAST/lr/c$k.bin"
   fi
 fi
 mkdir -p "$dir"
 local t=-
 if [ "$k" -ne 1 ];then t="$dir/carry.bin";fi
 until [ -f "$end" ];do sleep 3;done
 macmon pipe -i 1200 -s 0 >>"work/gpu-$p.txt" &
 pid=$!
 trap 'kill "$pid" 2>/dev/null || :' EXIT
 work/panel "$p" "$exp" "$size" "$dir" "$path" "$end" "$t" | tee -a "$dir/checks.txt"
 kill "$pid" 2>/dev/null || :
 wait "$pid" 2>/dev/null || :
 trap - EXIT
}
for k in {1..8};do
 for p in 0 3 4 2 1;do
  run_piece "$p" "$k"
 done
done
date -u
