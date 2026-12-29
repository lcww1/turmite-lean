#!/bin/bash
set -eu -o pipefail
ref="${PUB:-public}/studies/completed-trips/evidence/test"
until grep -q '^confirmed 1500000000000' work/baseline.log && grep -q 'work/test.end' work/test.log;do sleep 30;done
cmp work/seed/past.end "$ref/test.end"
cmp -n 9232 work/test.seeds "$ref/test.end"
gzip -dc "$ref/firstfour.csv.gz"|cmp - work/baseline.csv
gzip -dc "$ref/sites.csv.gz"|tail -n+2|cmp - work/baseline.sites
date -u
OMP_NUM_THREADS=3 nice -n 14 work/walk work work/fresh work/baseline.sites
cat work/{baseline,fresh}.csv|gzip -n -9 >evidence/test/firstfour.csv.gz
{ echo 'x,y,n';cat work/fresh.sites;} |gzip -n -9 >evidence/test/sites.csv.gz
date -u
