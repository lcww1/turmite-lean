#!/bin/bash
set -euo pipefail
mkdir run
cp "$BASE/evidence/lrrll/end.bin" run/c0.bin
python3 -B - <<'PY'
import os,struct,csv
from pathlib import Path
base=Path(os.environ['BASE'])/'evidence/lrrll'
x,y,d,p,b=struct.unpack('<iiii16384s',Path('run/c0.bin').read_bytes())
assert (x,y,d,p)==(6,-2,2,0) and max(b)<5 and sum(b)%5==0
stats=[(0,)*5]*64
for row in csv.DictReader((base/'terminal.csv').open()):
    assert int(row['T'])==12000000000000 and int(row['R'])==53
    stats[int(row['r'])]=tuple(int(row[k]) for k in ('visits','firstVisit','lastVisit','widestGap','firstHeavy'))
S=12000000000000
assert stats[26][0]==1166651 and not stats[26][-1] and stats[25][-1]==10764037500988
assert sum(x[0] for x in stats)==S
Path('run/report0.bin').write_bytes(struct.pack('<qii',S,53,2)+Path('run/c0.bin').read_bytes()+b''.join(struct.pack('<5q',*h) for h in stats))
T=S;B=1<<20;i=0
with open('run/stages','w') as f:
    while T<2*S:
        end=min(T+4096*B,2*S)
        i+=1
        print(i,(T-S)//B,(end-T+B-1)//B,(end-T-1)%B+1,end,file=f)
        T=end
PY
clang++ -O3 -std=c++20 -march=native src/cpu.cpp -o work/forward
date -u
while read -r i offset count len end;do
  if [ -e run/halt-after-stage ];then break; fi
  work/forward run/c$((i-1)).bin run/starts-$i.bin run/c$i.tmp "$count" "$offset" "$len" 2>run/progress-$i || { tail -2 run/progress-$i;exit 4; }
  test "$(tail -1 run/progress-$i|cut -d, -f1)" = "$end"
  mv run/c$i.tmp run/c$i.bin
  zstd -q -3 "run/starts-$i.bin" -o "run/starts-$i.bin.zst.tmp"
  zstd -qdc "run/starts-$i.bin.zst.tmp" | cmp - "run/starts-$i.bin"
  mv "run/starts-$i.bin.zst.tmp" "run/starts-$i.bin.zst"
  rm "run/starts-$i.bin"
  tail -1 run/progress-$i
done <run/stages
date -u
