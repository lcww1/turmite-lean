#!/bin/bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
p="${1:?extension output directory}"
mkdir -p "$p/data"
if [ "${2:-}" != --check-existing ];then
  python3 -B "$src/widen.py" "${2:?phase 2 cumulative monitor file at 2^38}" "$p"
  clang++ -mcpu=native -O3 -std=c++20 "$src/next.cpp" -o "$p/next"
  "$p/next" "$p/start.bin" "$p/states.bin" "$p/end.bin" 393216 1048576
fi
clang++ -Wall -O3 -std=c++20 -fobjc-arc -framework Foundation -framework Metal "$src/next.mm" -o "$p/monitor"
for f in layers records grid checkpoints;do head -1 "$src/../lrrll/$f.csv" >"$p/data/$f.csv";done
macmon pipe -i 1200 -s 0 >"$p/macmon.txt" &
pid=$!
trap 'kill "$pid" 2>/dev/null || :' EXIT
"$p/monitor" 2 "$p/states.bin" "$p/end.bin" "$p/data" "$p/before.bin" "$p/after.bin" 262144 >"$p/data/replay.txt"
kill "$pid" 2>/dev/null || :
wait "$pid" 2>/dev/null || :
trap - EXIT
cp "$p/end.bin" "$p/data/end.bin"
python3 -B "$src/terminal.py" "$p/after.bin" "$p/end.bin" "$p/data/terminal.csv"
cat "$p/data/replay.txt"
