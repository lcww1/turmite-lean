#!/bin/bash
set -euo pipefail
# from follow-up work root, PREV provides initial CPU block states
n="$1"; folder="$2"
if [ "$n" = 37 ];then chunks=(run/chunk-1.bin);part=1;else test "$n" = 38; chunks=(run/chunk-{1..3}.bin);part=3;fi
mkdir -p "$folder"
for p in rings tails;do
 args=("$folder/site-records.csv" "$folder/visits.csv")
 if [ "$p" = rings ];then args=("$folder/site-records.csv" "$folder/events.csv" "$folder/boards.csv");fi
 macmon pipe -i 1000 -s 0 >"work/macmon-$n-$p.jsonl" &
 mm=$!
 trap 'kill "$mm" 2>/dev/null || :' EXIT
 cat "$PREV/work/both.bin" "${chunks[@]}" | work/"$p" "$n" /dev/stdin "$folder/$p.csv" "work/end-$p-$n.bin" ${args[@]+"${args[@]}"} >"$folder/$p.log" 2>"work/$p-$n.log"
 kill "$mm" 2>/dev/null || :
 wait "$mm" 2>/dev/null || :
 trap - EXIT
 cmp "work/end-$p-$n.bin" "expansion/part-$part.bin"
 head -n "$(wc -l < "public-check/results/holdout/$p.csv")" "$folder/$p.csv" | cmp - "public-check/results/holdout/$p.csv"
 cat "$folder/$p.log"
done
for s in boards site-records;do
 head -n "$(wc -l < "public-check/results/$s.csv")" "$folder/$s.csv" | cmp - "public-check/results/$s.csv"
done
tail -1 "$folder/site-records.csv"
