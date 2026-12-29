#!/bin/bash
set -eu -o pipefail
until test -s evidence/test/sites.csv.gz && gzip -t evidence/test/sites.csv.gz && test -s evidence/test/radeon.txt;do sleep 20;done
export PYTHONDONTWRITEBYTECODE=1
python3 src/gpu_check.py public
python3 src/leaders.py public --write --extended
python3 src/greedy.py public --extended --requests
python3 src/density.py
g++ -O3 -std=c++20 src/extract.cpp -o work/extract
if test -s work/wanted;then
 nice -n 14 work/extract work/seed work <work/wanted >work/extra
else : >work/extra;fi
python3 src/pairs.py public --write --extended --extract work/extra "$OLD3/work/all.csv.gz" "$OLD6/work/test.csv" work/test.csv
python3 src/greedy.py public --extended
python3 src/flags.py public --write --extended
date -u
