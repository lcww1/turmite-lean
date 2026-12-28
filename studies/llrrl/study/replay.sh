#!/bin/bash
# Run from a fresh scratch workspace on an Apple Silicon Mac.
# Supply a new directory for evidence and checkpoints. No prior run is mutated.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
dir="${1:?supply a new output directory}"
mkdir "$dir"
cd "$dir"
mkdir work results results/holdout
export TMPDIR="$PWD/work" CLANG_MODULE_CACHE_PATH="$PWD/work/modcache"
for p in prefix seeds checkrings;do
  clang++ -Wall -O3 -std=c++20 "$here/$p.cpp" -o "work/$p"
done
for p in rings tails; do
  clang++ -Wall -O3 -std=c++17 -fobjc-arc -framework Foundation -framework Metal "$here/$p.mm" -o "work/$p"
done
work/prefix 35 results
work/seeds 35 work/checkpoints.bin 2>results/checkpoints.csv
work/rings 35 work/checkpoints.bin results/rings.csv results/end.bin >results/gpu.log
work/tails 35 work/checkpoints.bin results/gpu-tails.csv work/end-gpu.bin >results/gpu-tails.log
cmp results/end.bin work/end-gpu.bin
work/checkrings 35 results/end.bin results/cpu-rings.csv
work/seeds 35 work/second.bin results/end.bin results/holdout/end.bin 2>results/holdout/block-clocks.csv
cat work/checkpoints.bin work/second.bin >work/both.bin
for p in rings tails;do
  if [ "$p" = rings ]; then
    work/rings 36 work/both.bin results/holdout/rings.csv work/rings-end.bin \
      results/site-records.csv results/events.csv results/boards.csv >results/holdout/rings.log
  else
    work/tails 36 work/both.bin results/holdout/tails.csv work/tails-end.bin >results/holdout/tails.log
  fi
  cmp results/holdout/end.bin "work/$p-end.bin"
done
python3 -B "$here/verify.py" results
