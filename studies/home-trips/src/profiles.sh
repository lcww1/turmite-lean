#!/bin/bash
set -eu -o pipefail
until test -s evidence/test/sites.csv.gz && gzip -t evidence/test/sites.csv.gz;do sleep 20;done
python3 -B src/heights.py --write --save work/baseline.peaks work/fresh.peaks
python3 -B src/small.py --union |tee evidence/small.txt
date -u
