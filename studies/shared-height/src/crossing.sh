#!/bin/bash
set -eu -o pipefail
until test -s evidence/lrrll/crossing-end.bin && test -s evidence/lrrll/crossing.csv;do sleep 15;done
sleep 2
python3 -B src/check26.py original/study --bracket |tee evidence/crossing.txt
anchor=$(awk -F, 'NR==2{print $1}' evidence/lrrll/crossing.csv)
k=$(awk -v x="$anchor" '$5>x{print $1;exit}' run/stages)
until test -f "work/vk/ok-$((k+1))";do sleep 10;done
mkdir -p evidence/stage
for ((i=k-2;i<=k+1;i++));do cp "run/c$i.bin" "run/terminal$i.csv" evidence/stage;done
g++ -O3 -std=c++20 src/bracket.cpp -o work/bracket
nice -n 12 work/bracket $((k-2)) "$anchor" |tee evidence/continuous.txt
