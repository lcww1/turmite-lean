#!/bin/bash
# Run in a new folder after compiling src/deficit.mm. With one argument use
# the starts-1..26 and end-1..26 files of the public layer-visits replay.
set -euo pipefail
out=evidence/deficit
mkdir -p "$out"
macmon pipe -i 1100 -s 0 >work/gpu-deficit.txt &
pid=$!
trap 'kill "$pid" 2>/dev/null || :' EXIT
old=-
for i in {1..26};do
 last=262144
 if [ "$i" -eq 26 ];then last=69632;fi
 if [ $# -gt 0 ];then
  input="$1/starts-$i.bin";end="$1/end-$i.bin"
 elif [ "$i" = 1 ];then
  input="$PREV/work/both.bin";end="$PREV/results/holdout/end.bin"
 elif [ "$i" -le 4 ];then
  input="$LAST/run/chunk-$((i-1)).bin";end="$LAST/expansion/part-$((i-1)).bin"
 else
  input="$LAST/run/states-$((i-4)).bin";end="$LAST/run/c$((i-4)).bin"
 fi
 if [ "$i" = 1 ];then dd if="$input" of="$out/end-1.bin" bs=9232 skip=1 count=1 2>/dev/null;fi
 work/deficit 1 "$input" "$end" "$out" "$old" "work/d-$i.bin" "$last" | tee -a "$out/replay.txt"
 old="work/d-$i.bin"
done
cmp "$end" "$BASE/llrrl/end.bin"
python3 -B src/deficit.py evidence
