#!/bin/bash
# Apple Silicon, installed macmon, fresh output. Follow local storage policy.
set -euo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
export BASE="$(cd "$1/studies/five-phases" && pwd)"
mkdir "$2"
cd "$2"
mkdir work evidence
cp -R "$here/src" .
# Optional fresh replay of historical data using the 128-wide equivalent
# instead of the original 96-wide layout through 2^38.
if [ "${3:-}" = "--history" ];then
 D=evidence/west
 mkdir "$D"
 for f in edge rare;do head -1 "$here/evidence/west/$f.csv" >"$D/$f.csv";done
 clang++ -O3 -mcpu=native -std=c++20 "$BASE/src/cpu.cpp" -o work/old
 clang++ -DSMALL=0 -O3 -std=c++20 -fobjc-arc -framework Foundation -framework Metal src/history.mm -o work/h0
 python3 -B - "$here" <<'PY'
import re,sys
from pathlib import Path
Path('work/old0').write_bytes(bytes(16400))
t=0
with open('work/intervals','w') as f:
 for i,row in enumerate((Path(sys.argv[1])/'evidence/west/replay.txt').read_text().splitlines(),1):
    T,n=map(int,re.search(r'moves=(\d+) blocks=(\d+)',row).groups())
    assert t%262144==0 and n==(T-t+262143)//262144
    print(i,t//262144,n,(T-1)%262144+1,file=f)
    t=T
assert t==750000000000
PY
 old=-
 macmon pipe -i 1300 -s 0 >work/macmon-old.txt &
 watcher=$!
 trap 'kill "$watcher" 2>/dev/null || :' EXIT
 while read -r i off count len;do
  work/old "work/old$((i-1))" work/history.bin "work/old$i" "$count" "$off" "$len" 2>"work/old-$i.log"
  work/h0 2 work/history.bin "work/old$i" "$D" "$old" "work/repeat$i" "$len" >>"$D/replay.txt"
  old="work/repeat$i"
 done <work/intervals
 kill "$watcher" 2>/dev/null || :
 wait "$watcher" 2>/dev/null || :
 trap - EXIT
 cmp work/old36 "$BASE/evidence/lrrll/end.bin"
 for f in grid layers records checkpoints edge rare;do cmp "$D/$f.csv" "$here/$D/$f.csv";done
fi
bash src/cpu.sh
bash src/monitor.sh
cmp run/stages "$here/evidence/stages"
if [ -e work/repeat36 ];then cmp work/repeat36 run/report0.bin;fi
for a in evidence/lrrll/*;do
 if [ "$a" != evidence/lrrll/replay.txt ];then cmp "$here/$a" "$a";fi
done
