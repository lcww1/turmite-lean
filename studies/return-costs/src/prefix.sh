#!/bin/bash
# Extra prefix. Keep every ring until its crossing count reaches 20000.
set -euo pipefail
mkdir -p work evidence
sed -e 's/int peak=0;/int Y[48]={};/' -e 's/peak=max(peak,f);/if(c==2||c==3)Y[shell[j]]++;/' \
-e 's/g=max(g,min(22,peak-2));/while(g<22\&\&Y[g]>=20000)++g;/' \
-e 's/^ s.x=j%96-48;/ assert(g==22);s.x=j%96-48;/' src/edge.cpp >work/saturated.cpp
grep -q 'assert(g==22)' work/saturated.cpp
g++ -O3 -march=native -std=c++20 work/saturated.cpp -o work/saturated
work/saturated - work/early.csv work/early.seeds work/early.end 0 34359738368 1 0
cat work/early.seeds work/early.end | cmp -n $((2049*9232)) - work/head.seeds
awk -F',' '$6>=22' work/early.csv >work/early22
awk -F',' '$1<=34359738368 && $6>=22' work/head.csv |cmp work/early22 -
wc -l work/early.csv
{ echo 'move,x,y,heading,colour,ring,face';cat work/early.csv;awk -F',' '$1>34359738368' work/head.csv;cat work/middle.csv;tac work/reverse.csv; } |gzip -n -6 >work/all.csv.gz
sha256sum work/all.csv.gz
