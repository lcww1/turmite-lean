#!/bin/bash
set -euo pipefail
mkdir -p bank
phases="0 3 4"
if [ "${FRESH:-0}" = 1 ];then phases="0 1 2 3 4";fi
for p in $phases;do
 clang++ -std=c++20 -O3 -mcpu=native -DPHASE=$p src/phase.cpp -o work/phase$p
done
produce(){
 local p=$1 k
 mkdir -p bank/$p
 dd if=/dev/zero of=bank/$p/c0.bin bs=16400 count=1 2>/dev/null
 for k in {1..8};do
   work/phase$p bank/$p/c$((k-1)).bin bank/$p/start$k.bin bank/$p/c$k.tmp 16384 $(((k-1)*16384)) 2>bank/$p/progress$k
   mv bank/$p/c$k.tmp bank/$p/c$k.bin
   echo "$p: $(tail -1 bank/$p/progress$k)"
 done
}
produce 0 & p0=$!
produce 3 & p3=$!
produce 4 & p4=$!
wait "$p0";wait "$p3";wait "$p4"
if [ "${FRESH:-0}" = 1 ];then
  produce 1 & p1=$!
  produce 2 & p2=$!
  wait "$p1";wait "$p2"
fi
date -u
