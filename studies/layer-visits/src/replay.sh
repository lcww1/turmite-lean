#!/bin/bash
# Apple Silicon. Run in a fresh output directory. Keep assertions enabled.
# Full run generates about 48 GiB of raw blocks. --smoke runs 4 blocks per word.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
mkdir "${1:?pass a new output directory}"
cd "$1"
mkdir -p work llrrl lrrll lr
export TMPDIR="$PWD/work" CLANG_MODULE_CACHE_PATH="$PWD/work/modcache"
for app in reference fast lrrll;do
  clang++ -O3 -mcpu=native -std=c++20 "$src/$app.cpp" -o work/$app
done
for app in monitor absence;do
  clang++ -Wall -O3 -std=c++20 -fobjc-arc -framework Foundation -framework Metal "$src/$app.mm" -o work/$app
done
dd if=/dev/zero of=work/blank.bin bs=9232 count=1
watch_gpu(){
  macmon pipe -i 1000 -s 0 >>work/macmon.txt &
  watcher=$!
  trap 'kill "$watcher" 2>/dev/null || :' EXIT
  "$@"
  kill "$watcher" 2>/dev/null || :
  wait "$watcher" 2>/dev/null || :
  trap - EXIT
}
if [ "${2:-}" = "--smoke" ];then
  work/fast work/blank.bin work/test.bin work/one.bin 4 0
  work/lrrll work/blank.bin work/check.bin work/two.bin 4 0
  work/reference work/blank.bin work/ref.bin work/end.bin 4 0
  cmp work/test.bin work/ref.bin
  cmp work/end.bin work/one.bin
  watch_gpu work/monitor 1 work/test.bin work/one.bin llrrl - work/a.bin 262144
  watch_gpu work/monitor 2 work/check.bin work/two.bin lrrll - work/b.bin 262144
  watch_gpu work/absence 2 work/check.bin work/two.bin lrrll/gaps.csv - work/s.bin 262144
  python3 -B "$src/terminal.py" work/a.bin work/one.bin llrrl/terminal.csv
  python3 -B "$src/terminal.py" work/b.bin work/two.bin lrrll/terminal.csv
  python3 -B "$src/excursions.py" . --make
  exit
fi
seed=work/blank.bin
prev=-
off=0
for i in {1..26};do
  blocks=131072;end=262144
  if [ "$i" -le 4 ];then blocks=262144;fi
  if [ "$i" -eq 26 ];then blocks=$((3814698-off));end=69632;fi
  next=work/end-$i.bin
  file=work/starts-$i.bin
  if [ "$i" -eq 5 ];then
    work/reference "$seed" "$file" "$next" "$blocks" "$off"
  else
    work/fast "$seed" "$file" "$next" "$blocks" "$off" "$end"
  fi
  watch_gpu work/monitor 1 "$file" "$next" llrrl "$prev" work/ll-$i.bin "$end" >>replay.txt
  off=$((off+blocks))
  seed=$next
  prev=work/ll-$i.bin
done
cp "$seed" llrrl/end.bin
python3 -B "$src/terminal.py" "$prev" "$seed" llrrl/terminal.csv
seed=work/blank.bin
prev=-
old=-
for i in {1..8};do
  next=lr/c$i.bin
  file=lr/states-$i.bin
  work/lrrll "$seed" "$file" "$next" 131072 $(((i-1)*131072))
  watch_gpu work/monitor 2 "$file" "$next" lrrll "$prev" work/lr-$i.bin 262144 >>replay.txt
  watch_gpu work/absence 2 "$file" "$next" lrrll/gaps.csv "$old" work/side-$i.bin 262144 >>lrrll/side-replay.txt
  seed=$next
  prev=work/lr-$i.bin
  old=work/side-$i.bin
done
cp "$seed" lrrll/end.bin
python3 -B "$src/terminal.py" "$prev" "$seed" lrrll/terminal.csv
python3 -B "$src/witness.py" lrrll lr
python3 -B "$src/excursions.py" . --make
python3 -B "$src/match.py" llrrl/grid.csv matching
# Audit the regenerated data using the source scripts at their original location.
ln -s "$src" src
bash "$src/transfer.sh" work/extra "$prev"
cp -R work/extra/data transfer
cp "$src/../transfer/plan.txt" transfer/
python3 -B "$src/verify.py" .
for p in llrrl lrrll;do
  for f in records.csv grid.csv layers.csv terminal.csv end.bin excursions.csv checkpoints.csv;do
    cmp "$p/$f" "$src/../$p/$f"
  done
done
cmp lrrll/gaps.csv "$src/../lrrll/gaps.csv"
