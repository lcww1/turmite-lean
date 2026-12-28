#!/bin/bash
set -euo pipefail
: "${PUB:=public}"
mkdir -p work evidence
g++ -O3 -march=native -std=c++20 src/edge.cpp -o work/edge
A=$((1<<38))
B=$((41<<34))
C=1000000000000
gate="$PUB/studies/llrrl-layers/expansion/part-3.bin"
end="$PUB/studies/layer-visits/llrrl/end.bin"
slice(){
 work/edge "$2" "work/$1.csv" "work/$1.seeds" "work/$1.end" "$3" "$4" "$5" "$6" 2>"work/$1.log"
}
slice head - 0 "$A" 1 0 &
u=$!
slice middle "$gate" "$A" "$B" 22 0 &
v=$!
slice reverse "$end" "$B" "$C" 22 1 &
w=$!
wait "$u";cmp work/head.end "$gate"
wait "$v";wait "$w";cmp work/middle.end work/reverse.end
{ echo 'move,x,y,heading,colour,ring,face';cat work/head.csv work/middle.csv;tac work/reverse.csv; } |gzip -n -9 >evidence/boundary.csv.gz
cp work/middle.end evidence/join.bin
wc -l work/{head,middle,reverse}.csv
sha256sum work/{head,middle,reverse}.end
date -u
