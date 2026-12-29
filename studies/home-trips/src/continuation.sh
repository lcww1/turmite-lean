#!/bin/bash
set -euo pipefail
: "${PUB:=public}"
mkdir -p work evidence/test
g++ -std=c++20 -O3 -march=native "$PUB/studies/return-costs/src/edge.cpp" -o work/continuation
test ! -e work/test.seeds
date -u
nice -n 15 work/continuation "$PUB/studies/completed-trips/evidence/test/test.end" work/test.csv work/test.seeds work/test.end 1500000000000 3000000000000 22 0
cp work/test.end evidence/test/
{ echo 'move,x,y,heading,colour,ring,face';cat work/test.csv;}|gzip -n -9 >evidence/test/exterior.csv.gz
sha256sum work/test.seeds work/test.end
date -u
