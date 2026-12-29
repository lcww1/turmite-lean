#!/bin/bash
set -eu -o pipefail
root=work/twelve
g++ -std=c++20 -O3 -fopenmp -march=native src/walk.cpp -o "$root/walk"
gzip -dc original/study/evidence/six/sites.csv.gz | tail -n+2 > work/initial.sites
last=work/initial.sites
while read -r i a b;do
 d=$root/$i
 until test -f "$d/ready";do sleep 10;done
 if ! test -f "$d/ok";then
   echo "checking $i";date -u
   OMP_NUM_THREADS=3 nice -n 14 "$root/walk" "$d" "$d/ext" "$last" "$a" "$b" >"$d/sublog" 2>&1
   tail -1 "$d/sublog"
   (cd work/radeon
    if [ "$i" = 01 ];then TERM=xterm timeout 8s script -qec nvtop twelve-nvtop.log </dev/null >/dev/null 2>&1 & fi
    bin/check "../twelve/$i/test.seeds" "../twelve/$i/test.end" "$((b-a))" >"../twelve/$i/checked" 2>"../twelve/$i/gpu.log")
   head -1 "$d/checked"
   touch "$d/ok"
 fi
 last="$d/ext.sites"
done <"$root/jobs"
cat $root/??/checked >evidence/twelve/radeon.txt
{ echo "x,y,n";cat "$last"; }|gzip -n -9 >evidence/twelve/sites.csv.gz
{ gzip -dc original/study/evidence/six/firstfour.csv.gz;cat $root/??/ext.csv; } |gzip -n -9 >evidence/twelve/firstfour.csv.gz
python3 -B src/twelvecheck.py
python3 -B src/profile_input.py > work/input.peaks
nice -n 14 python3 -B src/heights.py --twelve --write --save work/input.peaks $root/??/ext.peaks
python3 -B src/bands.py --twelve --write
date -u
