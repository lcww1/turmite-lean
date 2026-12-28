#!/bin/bash
set -euo pipefail
: "${SEEDS:=work}"
D=evidence/test
g++ -std=c++20 -fopenmp -O3 -march=native src/firstfour.cpp -o work/count
OMP_NUM_THREADS=3 nice -n 15 work/count work work/later work/four.sites
{ gzip -cd evidence/firstfour.csv.gz;cat work/later.csv;}|gzip -n -9 >"$D/firstfour.csv.gz"
{ echo 'x,y,n';cat work/later.sites;}|gzip -n -9 >"$D/sites.csv.gz"
python3 -B src/leaders.py --write --extended
python3 -B src/allocate.py --write --extended >work/alloc2.log
gzip -cd "$D"/leaders.csv.gz | awk -F, 'NR>1&&$1<22{print $7,$1,$2,$3,$4,$10}'|nice -n 15 work/extract "$SEEDS" work >work/hits2.csv
python3 -B src/pairs.py --extended --extract work/hits2.csv "$SEEDS/all.csv.gz" work/test.csv --write
python3 -B src/verify_schedules.py --extended
python3 -B src/flags.py "${PUB:-public}" --extended --write
python3 -B src/events.py "${PUB:-public}" --extended
date -u
