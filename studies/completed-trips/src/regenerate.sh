#!/bin/bash
# Use a fresh scratch study copy, never the archived evidence directory.
set -euo pipefail
: "${PUB:=public}"
mkdir -p work evidence
export PUB
( export PUB; bash "$PUB/studies/return-costs/src/regenerate.sh" )
ln -s "$PWD/evidence/boundary.csv.gz" work/all.csv.gz
g++ -O3 -march=native -std=c++20 -fopenmp src/firstfour.cpp -o work/count
OMP_NUM_THREADS=3 work/count work work/four
gzip -n -9c work/four.csv >evidence/firstfour.csv.gz
python3 -B src/witness.py --seeds work --write
python3 -B src/allocate.py --write
python3 -B src/leaders.py --write
g++ -O3 -march=native -std=c++20 src/extract.cpp -o work/extract
gzip -cd evidence/leaders.csv.gz | awk -F, 'NR>1&&$1<22{print $7,$1,$2,$3,$4,$10}' | work/extract work work >work/hits.csv
python3 -B src/pairs.py --extract work/hits.csv work/all.csv.gz --write
python3 -B src/events.py "$PUB"
python3 -B src/verify_schedules.py
bash src/continuation.sh
bash src/after.sh
