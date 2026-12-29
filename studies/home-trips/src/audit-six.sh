#!/bin/bash
set -eu -o pipefail
root=work/six
g++ -std=c++20 -O3 -fopenmp -march=native src/walk.cpp -o "$root/walk"
until test -s work/fresh.sites && grep -q "confirmed 3000000000000" work/fresh.log;do sleep 15;done
last=work/fresh.sites
while read -r i a b;do
 d=$root/$i
 until test -f "$d/ready";do sleep 10;done
 if ! test -f "$d/ok";then
   echo "checking $i";date -u
   OMP_NUM_THREADS=3 nice -n 14 "$root/walk" "$d" "$d/ext" "$last" "$a" "$b" >"$d/sublog" 2>&1
   tail -1 "$d/sublog"
   (cd work/radeon
    if [ "$i" = 01 ];then TERM=xterm timeout 8s script -qec nvtop six-nvtop.log </dev/null >/dev/null 2>&1 & fi
    bin/check "../six/$i/test.seeds" "../six/$i/test.end" "$((b-a))" >"../six/$i/checked" 2>"../six/$i/gpu.log")
   head -1 "$d/checked"
   touch "$d/ok"
 fi
 last="$d/ext.sites"
done <"$root/jobs"
cat $root/??/checked >evidence/six/radeon.txt
{ echo "x,y,n";cat "$last"; }|gzip -n -9 >evidence/six/sites.csv.gz
cat work/{baseline,fresh}.csv $root/??/ext.csv |gzip -n -9 >evidence/six/firstfour.csv.gz
python3 -B src/sixcheck.py
nice -n 14 python3 -B src/heights.py --six --write --save work/baseline.peaks work/fresh.peaks $root/??/ext.peaks
date -u
