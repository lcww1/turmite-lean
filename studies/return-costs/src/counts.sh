#!/bin/bash
set -euo pipefail
: "${PUB:=public}"
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-4}"
g++ -O3 -march=native -fopenmp -std=c++20 src/counts.cpp -o work/counts
for name in head middle reverse; do
 until [ -e "work/$name.end" ] && [ "$(stat -c%s "work/$name.end")" = 9232 ];do sleep 5;done
 if [ "$name" = head ];then cmp work/head.end "$PUB/studies/llrrl-layers/expansion/part-3.bin";fi
 if [ "$name" = reverse ];then cmp work/middle.end work/reverse.end;fi
 work/counts "$PUB" "$name" 2>"work/$name.audit" || { tail -4 "work/$name.audit";exit 1; }
 tail -1 "work/$name.audit"
done
{ echo 'T,x,y,visits';cat work/{head,middle,reverse}.counts; } |gzip -n -9 >evidence/sites.csv.gz
date -u
