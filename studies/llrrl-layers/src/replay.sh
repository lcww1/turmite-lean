#!/bin/bash
# macOS. A new scratch directory and the published studies/llrrl directory.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
base="$(cd "${2:?path to the public studies/llrrl directory}" && pwd)"
(cd "$base" && shasum -a 256 -c SHA256SUMS)
mkdir "${1:?fresh output path}"
cd "$1"
mkdir -p expansion work run panels prospective
export PREV="$PWD" TMPDIR="$PWD/work" CLANG_MODULE_CACHE_PATH="$PWD/work/modcache"
ln -s "$base" public-check
clang++ -O3 -Wall -std=c++20 "$src/panel.cpp" -o work/panel
for n in 32 34;do
  panel=panels
  if [ "$n" = 34 ];then panel=prospective;fi
  for p in 0 1 2 3 4;do work/panel "$p" "$n" "$panel" >"$panel/end-$p.txt";done
  python3 -B "$src/transfer.py" "$panel"
done
# Recompute the reference checkpoint chain and compare the original join at 2^36.
clang++ -O3 -Wall -std=c++20 "$base/study/seeds.cpp" -o work/start
work/start 36 work/both.bin
clang++ -O3 -Wall -std=c++20 "$src/continue.cpp" -o work/continue
s="$base/results/holdout/end.bin"
for part in 1 2 3;do
  work/continue "$s" "run/chunk-$part.bin" "expansion/part-$part.bin" 262144 $((part*262144))
  s="expansion/part-$part.bin"
done
for p in rings tails;do
  clang++ -I"$base/study" -Wall -O3 -std=c++17 -fobjc-arc -framework Foundation -framework Metal "$src/$p.mm" -o work/$p
done
bash "$src/gpu.sh" 38 expansion
python3 -B "$src/match.py" expansion/boards.csv matching
python3 -B "$src/verify.py" . layers.csv
